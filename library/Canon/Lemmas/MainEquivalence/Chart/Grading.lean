import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.Comodule.GradedEquivalence
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Shear
import Canon.Lemmas.MainEquivalence.Chart.Exponential
import Canon.Lemmas.MainEquivalence.Chart.IntegralWeights

/-!
# Actions of the multiplicative group on torsors

An action of the multiplicative group on a torsor over its base is given by a vertical derivation
that is diagonalisable with integral eigenvalues. The vertical derivations are then sums of
derivations of integral weights, and those of weights other than zero are locally nilpotent. On a
family of torsors of a group that has a reduction to a torus every cocharacter of the torus acts.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsGrading`: the derivation of an action on a torsor.
* `SatakeTheory.CoarseFunctor.weightDerivations`: the vertical derivations of one weight.
* `SatakeTheory.CoarseFunctor.IsFamilyGrading`: the derivations of an action on a family.

## Main results

* `SatakeTheory.CoarseFunctor.IsGrading.mem_nilpotentDerivations`
* `SatakeTheory.CoarseFunctor.IsGrading.iSup_weightDerivations`
* `SatakeTheory.CoarseFunctor.exists_isFamilyGrading`
* `SatakeTheory.CoarseFunctor.IsFamilyGrading.exists_scale`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (HomAlong FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- A product of elements killed by powers of a derivation is killed by a power of it. -/
theorem pow_apply_mul_eq_zero {A : Type*} [CommRing A] [Algebra k A] {D : Module.End k A}
    (h : ∀ a b, D (a * b) = a * D b + b * D a) {s n m : ℕ} {a b : A} (ha : (D ^ n) a = 0)
    (hb : (D ^ m) b = 0) (hs : n + m ≤ s + 1) : (D ^ s) (a * b) = 0 := by
  induction s generalizing n m a b with
  | zero =>
    obtain rfl | rfl : n = 0 ∨ m = 0 := by omega
    · simp [show a = 0 from ha]
    · simp [show b = 0 from hb]
  | succ s ih =>
    obtain _ | n := n
    · simp [show a = 0 from ha]
    obtain _ | m := m
    · simp [show b = 0 from hb]
    rw [pow_succ, Module.End.mul_apply, h, map_add, ih ha (m := m) hb (by omega),
      ih hb (m := n) ha (by omega), add_zero]

variable (P) in
/-- The derivation of an action of the multiplicative group on a torsor over its base. -/
structure IsGrading (e : Module.End k P) : Prop where
  mem : e ∈ verticalDerivations P
  iSup_eigenspace : ⨆ m : ℤ, e.eigenspace (m : k) = ⊤

variable (P) in
/-- The vertical derivations of weight `w`. -/
def weightDerivations (e : Module.End k P) (w : ℤ) : Submodule k (Module.End k P) where
  carrier := {η | η ∈ verticalDerivations P ∧ ∀ a, e (η a) - η (e a) = (w : k) • η a}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun a ↦ by
    simp only [LinearMap.add_apply, map_add, smul_add, ← h.2, ← h'.2]
    abel⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' c η h := ⟨Submodule.smul_mem _ c h.1, fun a ↦ by
    simp only [LinearMap.smul_apply, map_smul, ← smul_sub, h.2, smul_comm (w : k) c]⟩

namespace IsGrading

variable [CharZero k] [Algebra.FiniteType k H] {e : Module.End k P}

omit [CharZero k] [Algebra.FiniteType k H] in
/-- Functions on the torsor are sums of eigenvectors. -/
theorem induction_on (he : IsGrading P e) {p : P → Prop} (a : P)
    (mem : ∀ m : ℤ, ∀ a ∈ e.eigenspace (m : k), p a) (add : ∀ a b, p a → p b → p (a + b)) :
    p a := by
  have ha : a ∈ ⨆ m : ℤ, e.eigenspace (m : k) := he.iSup_eigenspace ▸ trivial
  induction ha using Submodule.iSup_induction' with
  | mem m a ha => exact mem m a ha
  | zero => exact mem 0 0 (zero_mem _)
  | add a b _ _ ha hb => exact add a b ha hb

omit [Algebra.FiniteType k H] in
/-- The rows of a torsor are sums of eigenvectors for the action. -/
theorem iSup_eigenspace_mapRows (he : IsGrading P e) {n : ℕ} (c : Fin n → Fin n → H)
    (h : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 e) :
    ⨆ m : ℤ, Module.End.eigenspace (h.mapRows (c := c)) (m : k) = ⊤ := by
  refine Module.End.iSup_eigenspace_eq_top_of_injective (d := e.compLeft (Fin n))
    (f := ((P.rows c).restrictScalars k).subtype) Subtype.val_injective (fun _ ↦ rfl)
    (eq_top_iff.2 fun v _ ↦ ?_)
  rw [← Finset.univ_sum_single v]
  exact sum_mem fun j _ ↦ Module.End.apply_mem_iSup_eigenspace (f := LinearMap.single k _ j)
    (d := e.compLeft (Fin n)) (fun a ↦ funext fun i ↦ by
      by_cases h : i = j
      · subst h; simp
      · simp [h]) he.iSup_eigenspace (v j)

/-- Vertical derivations of a weight other than zero are locally nilpotent. -/
theorem mem_nilpotentDerivations (he : IsGrading P e) {w : ℤ} (hw : w ≠ 0) {η : Module.End k P}
    (hη : η ∈ weightDerivations P e w) : η ∈ nilpotentDerivations P := by
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  have h₁ : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 e := he.mem
  have h₂ : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 η := hη.1
  obtain ⟨N, hN⟩ := Module.End.exists_pow_eq_zero_of_commutator (B := B)
    (g := h₂.mapRows (c := c)) (he.iSup_eigenspace_mapRows c h₁)
    (fun b v ↦ by simp [h₁.mapRows_smul]) hw fun v ↦ Subtype.ext (funext fun j ↦ hη.2 _)
  refine ⟨hη.1, fun a ↦ ?_⟩
  have ha : a ∈ Algebra.adjoin B {a : P | ∃ v ∈ P.rows c, ∃ j, v j = a} :=
    P.isTorsor.adjoin_entries_eq_top hc htop ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨v, hv, j, rfl⟩ := ha
    have h (N : ℕ) : (η ^ N) (v j) = (((h₂.mapRows ^ N) ⟨v, hv⟩ : P.rows c) : Fin n → P) j := by
      induction N with
      | zero => rfl
      | succ N ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
    exact ⟨N, by rw [h, hN]; rfl⟩
  | algebraMap b => exact ⟨1, by rw [pow_one, h₂.apply_algebraMap]; exact map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨max n m, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hn,
      Module.End.pow_map_zero_of_le (le_max_right _ _) hm, add_zero]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨_, pow_apply_mul_eq_zero h₂.leibniz hn hm (Nat.le_succ _)⟩

/-- Vertical derivations are sums of derivations of integral weights. -/
theorem iSup_weightDerivations (he : IsGrading P e) :
    ⨆ w, weightDerivations P e w = verticalDerivations P := by
  refine le_antisymm (iSup_le fun w η hη ↦ hη.1) fun η hη ↦ ?_
  obtain ⟨r, b, d, hd, -⟩ := exists_adjointMatrix k H
  obtain ⟨v, hv⟩ := (adjointDerivation P hd).surjective ⟨η, hη⟩
  obtain rfl : (adjointDerivation P hd v).1 = η := congrArg Subtype.val hv
  have h : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 e := he.mem
  have hv : v ∈ ⨆ m : ℤ, Module.End.eigenspace h.mapRows (m : k) :=
    he.iSup_eigenspace_mapRows _ h ▸ trivial
  clear * -hv
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    refine Submodule.mem_iSup_of_mem m ⟨(adjointDerivation P hd v).2, fun a ↦ ?_⟩
    have := adjointDerivation_mapRows hd h v
    rw [Module.End.mem_eigenspace_iff.1 hv, map_smul] at this
    exact (LinearMap.congr_fun this a).symm
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw

omit [Algebra.FiniteType k H] in
/-- A map of torsors followed by the action of a unit of the base. -/
theorem exists_scale (he : IsGrading P e) (h : AffineTorsor.Hom ψ P P') (u : B'ˣ) :
    ∃ g : AffineTorsor.Hom ψ P P', ∀ m : ℤ, ∀ a ∈ e.eigenspace (m : k),
      g.toAlgHom a = algebraMap B' P' ↑(u ^ m) * h.toAlgHom a := by
  have he' : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 e := he.mem
  obtain ⟨L, hL⟩ := Module.End.exists_linearMap_of_eigenspace he.iSup_eigenspace fun m ↦
    LinearMap.mulLeft k (algebraMap B' P' ↑(u ^ m)) ∘ₗ h.toAlgHom.toLinearMap
  have hb (b : B) : algebraMap B P b ∈ e.eigenspace ((0 : ℤ) : k) :=
    Module.End.mem_eigenspace_iff.2 (by rw [he'.apply_algebraMap]; simp)
  have hLb (b : B) : L (algebraMap B P b) = algebraMap B' P' (ψ b) := by
    rw [hL 0 _ (hb b)]
    simp [h.map_algebraMap]
  refine ⟨⟨AlgHom.ofLinearMap L ?_ fun a b ↦ ?_, ?_, hLb⟩, hL⟩
  · simpa using hLb 1
  · induction a using he.induction_on with
    | add a a' ha ha' => rw [add_mul, map_add, map_add, ha, ha', add_mul]
    | mem m a ha =>
      induction b using he.induction_on with
      | add b b' hb hb' => rw [mul_add, map_add, map_add, hb, hb', mul_add]
      | mem n b hb =>
        rw [hL m a ha, hL n b hb, hL (m + n) (a * b) (Module.End.mem_eigenspace_iff.2 ?_)]
        · simp only [zpow_add, Units.val_mul, map_mul, LinearMap.comp_apply,
            LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
          ring
        · rw [he'.leibniz, Module.End.mem_eigenspace_iff.1 ha, Module.End.mem_eigenspace_iff.1 hb]
          simp [add_smul, add_comm, mul_comm b]
  · refine LinearMap.ext fun a ↦ ?_
    change L.rTensor H (P.coaction.coact a) = P'.coaction.coact (L a)
    induction a using he.induction_on with
    | add a b ha hb => simp only [map_add, ha, hb]
    | mem m a ha =>
      rw [Module.End.rTensor_apply_eq_of_eigenspace (hL m) (by
        rw [he'.isEquivariant.apply, Module.End.mem_eigenspace_iff.1 ha, map_smul]), hL m a ha]
      exact ((P'.isAlgebraCoaction.isEquivariant_mulLeft
        (P'.isTorsor.isInvariantOver _)).comp h.isEquivariant).apply a

end IsGrading

section Cocharacter

variable {X : Type u} [AddCommGroup X]

/-- The action of a cocharacter of a torus on a comodule, as an endomorphism. -/
def cocharacterEnd {M : Type u} [AddCommGroup M] [Module k M]
    (Q : RightComodule k (AddMonoidAlgebra k X) M) (ν : X →+ ℤ) : Module.End k M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ
    (HopfAlgebra.characterForm ((Int.castAddHom k).comp ν)).lTensor M ∘ₗ Q.coact

variable {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {Q : RightComodule k (AddMonoidAlgebra k X) M} {Q' : RightComodule k (AddMonoidAlgebra k X) N}
  {ν : X →+ ℤ}

/-- A cocharacter acts on the vectors of a weight by its pairing with the weight. -/
theorem cocharacterEnd_apply {a : M} {χ : X} (h : Q.coact a = a ⊗ₜ .single χ 1) :
    cocharacterEnd Q ν a = (ν χ : k) • a := by
  simp [cocharacterEnd, h, HopfAlgebra.characterForm_single]

/-- Equivariant maps commute with cocharacters. -/
theorem apply_cocharacterEnd {f : M →ₗ[k] N} (hf : Q.IsEquivariant Q' f) (a : M) :
    f (cocharacterEnd Q ν a) = cocharacterEnd Q' ν (f a) := by
  simp only [cocharacterEnd, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hf.apply,
    RightComodule.rid_lTensor_rTensor]

variable (Q) in
/-- Comodules of a torus are sums of vectors of one weight. -/
theorem weight_induction {p : M → Prop} (a : M)
    (mem : ∀ χ a, Q.coact a = a ⊗ₜ .single χ 1 → p a) (add : ∀ a b, p a → p b → p (a + b)) :
    p a := by
  let V : Comod k (AddMonoidAlgebra k X) :=
    { carrier := M
      coact := Q.coact
      coassoc := Q.coassoc
      counit := LinearMap.ext fun a ↦ (TensorProduct.rid k M).injective
        ((Q.rid_lTensor_counit_coact a).trans (by simp)) }
  rw [← Comod.sum_weightFamily V a]
  refine Finset.sum_induction _ p add (mem 0 0 (by simp)) fun χ _ ↦ mem χ _ ?_
  exact Comod.weightProj_mem V χ a

variable (ν) in
/-- Cocharacters act on torsors of a torus. -/
theorem isGrading_cocharacterEnd (F : AffineTorsor k (AddMonoidAlgebra k X) B) :
    IsGrading F (cocharacterEnd F.coaction ν) where
  mem :=
    { leibniz := fun a b ↦ by
        simp only [AffineTorsor.Hom.id_toAlgHom, AlgHom.id_apply]
        induction a using weight_induction F.coaction with
        | add a a' ha ha' => rw [add_mul, map_add, map_add, ha, ha']; ring
        | mem χ a ha =>
          induction b using weight_induction F.coaction with
          | add b b' hb hb' => rw [mul_add, map_add, map_add, hb, hb']; ring
          | mem ψ b hb =>
            rw [cocharacterEnd_apply ha, cocharacterEnd_apply hb,
              cocharacterEnd_apply (a := a * b) (χ := χ + ψ) (by
                rw [F.isAlgebraCoaction.coact_mul, ha, hb]
                simp [AddMonoidAlgebra.single_mul_single])]
            simp [add_smul, add_comm, mul_comm b]
      isEquivariant := LinearMap.ext fun a ↦ by
        simp only [LinearMap.comp_apply]
        induction a using weight_induction F.coaction with
        | add a b ha hb => simp only [map_add, ha, hb]
        | mem χ a ha => simp [ha, cocharacterEnd_apply ha, smul_tmul']
      apply_algebraMap := fun b ↦ by
        rw [cocharacterEnd_apply (χ := 0) ((mem_invariants.1 (F.isTorsor.isInvariantOver b)))]
        simp }
  iSup_eigenspace := eq_top_iff.2 fun a _ ↦ by
    induction a using weight_induction F.coaction with
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | mem χ a ha =>
      exact Submodule.mem_iSup_of_mem (ν χ)
        (Module.End.mem_eigenspace_iff.2 (cocharacterEnd_apply ha))

/-- Cocharacters act on torsors that have a reduction to the torus. -/
theorem exists_isGrading_of_homAlong [CharZero k] [Algebra.FiniteType k H]
    {π : H →ₐc[k] AddMonoidAlgebra k X} {F : AffineTorsor k (AddMonoidAlgebra k X) B}
    (r : HomAlong π (AlgHom.id k B) P F) (ν : X →+ ℤ) :
    ∃ e, IsGrading P e ∧ ∀ a, r.shearHom (e a) =
      (cocharacterEnd F.coaction ν).rTensor H (r.shearHom a) := by
  let d := cocharacterEnd F.coaction ν
  have hd : IsTorsorDerivation (AffineTorsor.Hom.id F) 0 d := (isGrading_cocharacterEnd ν F).mem
  have hD (z w : F ⊗[k] H) : d.rTensor H (z * w) = z * d.rTensor H w + w * d.rTensor H z := by
    induction z with
    | zero => simp
    | add z z' hz hz' => rw [add_mul, map_add, map_add, hz, hz']; ring
    | tmul a f =>
      induction w with
      | zero => simp
      | add w w' hw hw' => rw [mul_add, map_add, map_add, hw, hw']; ring
      | tmul b g => simp [hd.leibniz, add_tmul, mul_comm g]
  have hB (b : B) : d.rTensor H (r.shearHom (algebraMap B P b)) = 0 := by
    rw [r.shearHom_apply, mem_invariants.1 (P.isTorsor.isInvariantOver b)]
    simp [r.map_algebraMap, hd.apply_algebraMap]
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  have key (a : P) : ∃ a', r.shearHom a' = d.rTensor H (r.shearHom a) := by
    have ha : a ∈ Algebra.adjoin B {a : P | ∃ v ∈ P.rows c, ∃ j, v j = a} :=
      P.isTorsor.adjoin_entries_eq_top hc htop ▸ trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨v, hv, j, rfl⟩ := ha
      obtain ⟨v', hv'⟩ := (r.bijective_mapRows hc).2 (hd.mapRows (r.mapRows ⟨v, hv⟩))
      refine ⟨(v' : Fin n → P) j, ?_⟩
      rw [r.shearHom_apply, r.shearHom_apply, (IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j,
        (IsAlgebraCoaction.mem_equivariantRows _ _).1 v'.2 j]
      simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ← r.mapRows_apply, hv']
      rfl
    | algebraMap b => exact ⟨0, by rw [hB, map_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, map_add, map_add, ha, hb]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a * b' + b * a', by rw [map_add, map_mul, map_mul, map_mul, hD, ha, hb]⟩
  choose e he using key
  have hr := r.injective_shearHom
  let e' : Module.End k P :=
    { toFun := e
      map_add' := fun a b ↦ hr (by simp only [map_add, he])
      map_smul' := fun t a ↦ hr (by simp only [map_smul, he, RingHom.id_apply]) }
  refine ⟨e', ⟨⟨fun a b ↦ hr ?_, LinearMap.ext fun a ↦ ?_, fun b ↦ hr ?_⟩, ?_⟩, he⟩
  · refine (he _).trans ?_
    rw [map_mul, hD, ← he, ← he, ← map_mul, ← map_mul, ← map_add]
    rfl
  · have h₁ {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
        (f : M →ₗ[k] N) (w : M ⊗[k] H) : (f.rTensor H).rTensor H
          ((TensorProduct.assoc k M H H).symm ((Coalgebra.comul (R := k)).lTensor M w)) =
        (TensorProduct.assoc k N H H).symm
          ((Coalgebra.comul (R := k)).lTensor N (f.rTensor H w)) := by
      induction w with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | tmul m h =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        induction Coalgebra.comul (R := k) h with
        | zero => simp
        | add w w' hw hw' => simp only [tmul_add, map_add, hw, hw']
        | tmul x y => simp
    have h₂ (a : P) : r.shearHom.toLinearMap.rTensor H (P.coaction.coact a) =
        (TensorProduct.assoc k F H H).symm
          ((Coalgebra.comul (R := k)).lTensor F (r.shearHom a)) := by
      rw [r.shearHom_apply, ← h₁, ← P.coaction.assoc_rTensor_coact, LinearEquiv.symm_apply_apply,
        ← LinearMap.rTensor_comp_apply]
      exact congrArg (fun f : P →ₗ[k] F ⊗[k] H ↦ f.rTensor H _) (LinearMap.ext r.shearHom_apply)
    have h₃ : r.shearHom.toLinearMap ∘ₗ e' = d.rTensor H ∘ₗ r.shearHom.toLinearMap :=
      LinearMap.ext he
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) r.shearHom.toLinearMap hr ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, ← LinearMap.rTensor_comp_apply, h₃,
      LinearMap.rTensor_comp_apply, h₂, h₁, show r.shearHom (e' a) = _ from he a]
  · exact (he _).trans ((hB b).trans (by simp))
  · refine Module.End.iSup_eigenspace_eq_top_of_injective (f := r.shearHom.toLinearMap) hr he
      (eq_top_iff.2 fun z _ ↦ ?_)
    induction z with
    | zero => exact zero_mem _
    | add z w hz hw => exact add_mem (hz trivial) (hw trivial)
    | tmul a f =>
      exact Module.End.apply_mem_iSup_eigenspace (f := (TensorProduct.mk k F H).flip f)
        (fun _ ↦ rfl) (isGrading_cocharacterEnd ν F).iSup_eigenspace a

omit [CommRing B'] [Algebra k B'] in
/-- The functions of a torsor on a reduction times the group restrict to the reduction. -/
theorem rid_counit_shearHom {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
    {F : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) P F) (a : P) :
    TensorProduct.rid k F ((Coalgebra.counit (R := k)).lTensor F (r.shearHom a)) =
      r.toAlgHom a := by
  rw [r.shearHom_apply, RightComodule.rid_lTensor_rTensor,
    RightComodule.rid_lTensor_counit_coact, AlgHom.toLinearMap_apply]

/-- The actions of a cocharacter on torsors commute with maps of the torsors and of their
reductions. -/
theorem apply_eq_of_comp_eq {π : H →ₐc[k] AddMonoidAlgebra k X}
    {F : AffineTorsor k (AddMonoidAlgebra k X) B} {F' : AffineTorsor k (AddMonoidAlgebra k X) B'}
    {r : HomAlong π (AlgHom.id k B) P F} {r' : HomAlong π (AlgHom.id k B') P' F'}
    {ι : AffineTorsor.Hom ψ P P'} {κ : AffineTorsor.Hom ψ F F'}
    (h : r'.toAlgHom.comp ι.toAlgHom = κ.toAlgHom.comp r.toAlgHom) {e : Module.End k P}
    {e' : Module.End k P'}
    (he : ∀ a, r.shearHom (e a) = (cocharacterEnd F.coaction ν).rTensor H (r.shearHom a))
    (he' : ∀ a, r'.shearHom (e' a) = (cocharacterEnd F'.coaction ν).rTensor H (r'.shearHom a))
    (a : P) : e' (ι.toAlgHom a) = ι.toAlgHom (e a) := by
  have h₀ : r'.toAlgHom.toLinearMap ∘ₗ ι.toAlgHom.toLinearMap =
      κ.toAlgHom.toLinearMap ∘ₗ r.toAlgHom.toLinearMap := congrArg AlgHom.toLinearMap h
  have h₁ (a : P) : r'.shearHom (ι.toAlgHom a) =
      κ.toAlgHom.toLinearMap.rTensor H (r.shearHom a) := by
    rw [r'.shearHom_apply, r.shearHom_apply, ← LinearMap.rTensor_comp_apply, ← h₀,
      LinearMap.rTensor_comp_apply, ι.isEquivariant.apply, AlgHom.toLinearMap_apply]
  have h₂ : cocharacterEnd F'.coaction ν ∘ₗ κ.toAlgHom.toLinearMap =
      κ.toAlgHom.toLinearMap ∘ₗ cocharacterEnd F.coaction ν :=
    LinearMap.ext fun a ↦ (apply_cocharacterEnd κ.isEquivariant a).symm
  refine r'.injective_shearHom ?_
  rw [he', h₁, h₁, he, ← LinearMap.rTensor_comp_apply, h₂, LinearMap.rTensor_comp_apply]

end Cocharacter

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- The derivations of an action of the multiplicative group on a family of torsors. -/
structure IsFamilyGrading (T : TwoChartTorsor H C R) (e₀ : Module.End k T.P₀)
    (e₁ : Module.End k T.P₁) (e : Module.End k T.P) : Prop where
  isGrading₀ : IsGrading T.P₀ e₀
  isGrading₁ : IsGrading T.P₁ e₁
  isGrading : IsGrading T.P e
  map_ι₀ : ∀ a, e (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (e₀ a)
  map_ι₁ : ∀ a, e (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (e₁ a)

/-- Cocharacters of a torus act on families of torsors that have a reduction to the torus. -/
theorem exists_isFamilyGrading [CharZero k] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X]
    {π : H →ₐc[k] AddMonoidAlgebra k X} {F : TwoChartTorsor (AddMonoidAlgebra k X) C R}
    (r : FamilyAlong π T F) (ν : X →+ ℤ) :
    ∃ e₀ e₁ e d₀ d₁ d, IsFamilyGrading T e₀ e₁ e ∧ IsFamilyGrading F d₀ d₁ d ∧
      (∀ a, r.hom₀.toAlgHom (e₀ a) = d₀ (r.hom₀.toAlgHom a)) ∧
      (∀ a, r.hom₁.toAlgHom (e₁ a) = d₁ (r.hom₁.toAlgHom a)) ∧
      (∀ a, r.hom.toAlgHom (e a) = d (r.hom.toAlgHom a)) ∧
      ∀ a χ, F.P.coaction.coact a = a ⊗ₜ .single χ 1 → d a = (ν χ : k) • a := by
  obtain ⟨e₀, he₀, hs₀⟩ := exists_isGrading_of_homAlong r.hom₀ ν
  obtain ⟨e₁, he₁, hs₁⟩ := exists_isGrading_of_homAlong r.hom₁ ν
  obtain ⟨e, he, hs⟩ := exists_isGrading_of_homAlong r.hom ν
  have hr {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
      {F : AffineTorsor k (AddMonoidAlgebra k X) B} (r : HomAlong π (AlgHom.id k B) P F)
      {e : Module.End k P} (he : ∀ a, r.shearHom (e a) =
        (cocharacterEnd F.coaction ν).rTensor H (r.shearHom a)) (a : P) :
      r.toAlgHom (e a) = cocharacterEnd F.coaction ν (r.toAlgHom a) := by
    rw [← rid_counit_shearHom, he, RightComodule.rid_lTensor_rTensor, rid_counit_shearHom]
  exact ⟨e₀, e₁, e, _, _, _, ⟨he₀, he₁, he, apply_eq_of_comp_eq r.comm₀ hs₀ hs,
    apply_eq_of_comp_eq r.comm₁ hs₁ hs⟩, ⟨isGrading_cocharacterEnd ν F.P₀,
    isGrading_cocharacterEnd ν F.P₁, isGrading_cocharacterEnd ν F.P,
    fun a ↦ (apply_cocharacterEnd F.ι₀.isEquivariant a).symm,
    fun a ↦ (apply_cocharacterEnd F.ι₁.isEquivariant a).symm⟩, hr r.hom₀ hs₀, hr r.hom₁ hs₁,
    hr r.hom hs, fun a χ ↦ cocharacterEnd_apply⟩

/-- A map of families followed by the action of a unit. -/
theorem IsFamilyGrading.exists_scale [CharZero k] {e₀ : Module.End k T.P₀}
    {e₁ : Module.End k T.P₁} {e : Module.End k T.P} (he : IsFamilyGrading T e₀ e₁ e)
    {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T') (u : R'ˣ) :
    ∃ g : TwoChartTorsor.Hom f T T',
      (∀ (m : ℤ), ∀ a ∈ e₀.eigenspace (m : k), g.map₀ a = paramHom T'.P₀ ↑(u ^ m) * h.map₀ a) ∧
      (∀ (m : ℤ), ∀ a ∈ e₁.eigenspace (m : k), g.map₁ a = paramHom T'.P₁ ↑(u ^ m) * h.map₁ a) ∧
      ∀ (m : ℤ), ∀ a ∈ e.eigenspace (m : k), g.map a = paramHom T'.P ↑(u ^ m) * h.map a := by
  obtain ⟨g₀, hg₀⟩ := he.isGrading₀.exists_scale h.hom₀ (u.map (algebraMap R' (R' ⊗[k] C.A₀)))
  obtain ⟨g₁, hg₁⟩ := he.isGrading₁.exists_scale h.hom₁ (u.map (algebraMap R' (R' ⊗[k] C.A₁)))
  obtain ⟨g, hg⟩ := he.isGrading.exists_scale h.homOverlap (u.map (algebraMap R' (R' ⊗[k] C.A)))
  simp only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] at hg₀ hg₁ hg
  refine ⟨⟨g₀.toAlgHom, g₁.toAlgHom, g.toAlgHom, g₀.map_algebraMap, g₁.map_algebraMap,
    g.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant, g.isEquivariant, AlgHom.ext fun a ↦ ?_,
    AlgHom.ext fun a ↦ ?_⟩, hg₀, hg₁, hg⟩
  · induction a using he.isGrading₀.induction_on with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mem m a ha =>
      change g.toAlgHom (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (g₀.toAlgHom a)
      rw [hg m _ (Module.End.mem_eigenspace_iff.2 (by
        rw [he.map_ι₀, Module.End.mem_eigenspace_iff.1 ha, map_smul])), hg₀ m a ha, map_mul]
      exact congrArg₂ (· * ·) (apply_ι₀_paramHom T' _).symm (h.map_ι₀ a)
  · induction a using he.isGrading₁.induction_on with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mem m a ha =>
      change g.toAlgHom (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (g₁.toAlgHom a)
      rw [hg m _ (Module.End.mem_eigenspace_iff.2 (by
        rw [he.map_ι₁, Module.End.mem_eigenspace_iff.1 ha, map_smul])), hg₁ m a ha, map_mul]
      exact congrArg₂ (· * ·) (apply_ι₁_paramHom T' _).symm (h.map_ι₁ a)

end SatakeTheory.CoarseFunctor
