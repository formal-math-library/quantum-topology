import Canon.Lemmas.StableMappingClass.Recon.Transfer.Cap
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# The projection formula

Integration along the fibres of a surface fibration is linear over the base: the integral of
`p^* γ ∪ a` is `γ ∪` the integral of `a`, up to a coboundary. For a cocycle `γ` that vanishes on
degenerate simplices the cap of a transfer by `p^* γ` and the product of `γ` with the transfer
satisfy one recursion and start at one value of the class of the fibre; every cocycle is
cohomologous to one of this kind. All coboundaries can be taken of cochains that vanish on a given
subcomplex of the base on which `γ` vanishes, as needed for classes with supports.

## Main definitions

* `StableMappingClass.FibreTransfer.relCoboundaries`: coboundaries of cochains vanishing on a
  subcomplex.

## Main results

* `StableMappingClass.FibreTransfer.exists_cohomologous_normalised`: normalised cocycles.
* `StableMappingClass.FibreTransfer.IsTransfer.integral_cup_rel`: **the projection formula**, with
  supports.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology (frontFace backFace cochainCupAux cochainCupAux_apply)
open AlgebraicTopology.DoldKan

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k : Type u} [CommRing k] {E B B' : SSet.{u}}

/-- The cochains that vanish on a subcomplex. -/
def vanishingCochains (k : Type u) [CommRing k] (A : B.Subcomplex) (n : ℕ) :
    Submodule k (B _⦋n⦌ → k) where
  carrier := {c | ∀ s ∈ A.obj (op ⦋n⦌), c s = 0}
  zero_mem' _ _ := rfl
  add_mem' hc hc' s hs := by rw [Pi.add_apply, hc s hs, hc' s hs, add_zero]
  smul_mem' r _ hc s hs := by rw [Pi.smul_apply, hc s hs, smul_zero]

/-- The coboundaries of the cochains that vanish on a subcomplex. -/
def relCoboundaries (k : Type u) [CommRing k] (A : B.Subcomplex) :
    (n : ℕ) → Submodule k (B _⦋n⦌ → k) := fun n =>
  match n with
  | 0 => ⊥
  | m + 1 => (vanishingCochains k A m).map (dCochain k B m)

/-- The homotopy between a projection of Dold and Kan and the identity is natural. -/
theorem homotopyPToId_hom_naturality {C : Type*} [Category* C] [Preadditive C]
    {X Y : SimplicialObject C} (φ : X ⟶ Y) (q n : ℕ) :
    φ.app (op ⦋n⦌) ≫ (homotopyPToId Y q).hom n (n + 1) =
      (homotopyPToId X q).hom n (n + 1) ≫ φ.app (op ⦋n + 1⦌) := by
  induction q with
  | zero => simp [homotopyPToId]
  | succ q ih =>
    have h₁ : ∀ Z : SimplicialObject C,
        ((Homotopy.nullHomotopy' (hσ' (X := Z) q)).compLeft (P q)).hom n (n + 1) =
          (P q).f n ≫ hσ' q n (n + 1) rfl :=
      fun Z => congrArg ((P q).f n ≫ ·) (dif_pos rfl)
    simp only [AlgebraicTopology.AlternatingFaceMapComplex.obj_X, homotopyPToId, homotopyHσToZero,
      Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, Homotopy.add_hom, add_zero, zero_add,
      Preadditive.comp_add, ih, Preadditive.add_comp, add_right_inj]
    refine (congrArg (φ.app (op ⦋n⦌) ≫ ·) (h₁ Y)).trans
      (Eq.trans ?_ (congrArg (· ≫ φ.app (op ⦋n + 1⦌)) (h₁ X)).symm)
    rw [← Category.assoc, P_f_naturality, Category.assoc]
    exact (congrArg ((P q).f n ≫ ·) (hσ'_naturality q n (n + 1) rfl φ)).trans
      (Category.assoc _ _ _).symm

/-- Every cocycle is cohomologous to one that vanishes on the degenerate simplices, through a
cochain vanishing on every subcomplex on which the cocycle vanishes. -/
theorem exists_cohomologous_normalised {q : ℕ} {γ : B _⦋q⦌ → k} (hγ : SSet.coboundary γ = 0)
    {A : B.Subcomplex} (hγA : γ ∈ vanishingCochains k A q) :
    ∃ γ₀ : B _⦋q⦌ → k, SSet.coboundary γ₀ = 0 ∧ γ - γ₀ ∈ relCoboundaries k A q ∧
      γ₀ ∈ vanishingCochains k A q ∧
      ∀ {m : ℕ} (θ : ⦋q⦌ ⟶ ⦋m⦌), ¬Mono θ → ∀ τ, γ₀ (B.map θ.op τ) = 0 := by
  let M : SimplicialObject (ModuleCat.{u} k) :=
    ((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).obj B
  let ev : ∀ j, (B _⦋j⦌ → k) → (Chains k B j →ₗ[k] k) := fun _ a => Finsupp.linearCombination k a
  let P : Chains k B q →ₗ[k] Chains k B q :=
    (HomologicalComplex.Hom.f (PInfty (X := M)) q).hom
  let γ₀ : B _⦋q⦌ → k := fun s => ev q γ (P (Finsupp.single s 1))
  have hev : ev q γ ∘ₗ P = ev q γ₀ := Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by
    simp [ev, γ₀])
  have hd : ∀ j (c : Chains k B (j + 1)),
      ((AlgebraicTopology.AlternatingFaceMapComplex.obj M).d (j + 1) j).hom c =
        chainBoundary j c := fun j c => by
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  have hkill : ∀ c, ev q γ (chainBoundary q c) = 0 := fun c => by
    change Finsupp.linearCombination k γ _ = 0
    rw [← linearCombination_coboundary, hγ, Finsupp.linearCombination_zero, LinearMap.zero_apply]
  let MA : SimplicialObject (ModuleCat.{u} k) :=
    ((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).obj A.toSSet
  let ι : MA ⟶ M := ((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).map A.ι
  have hι : ∀ {i j} (g : MA.obj (op ⦋i⦌) ⟶ MA.obj (op ⦋j⦌)) (g' : M.obj (op ⦋i⦌) ⟶ M.obj (op ⦋j⦌)),
      ι.app (op ⦋i⦌) ≫ g' = g ≫ ι.app (op ⦋j⦌) → ∀ b : B _⦋j⦌ → k, b ∈ vanishingCochains k A j →
        ∀ s ∈ A.obj (op ⦋i⦌), ev j b (g'.hom (Finsupp.single s 1)) = 0 := by
    intro i j g g' h b hb s hs
    let x : A.toSSet _⦋i⦌ →₀ k := Finsupp.single ⟨s, hs⟩ 1
    have hx : (ι.app (op ⦋i⦌)).hom x = Finsupp.single s (1 : k) := Finsupp.mapDomain_single
    rw [← hx]
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
    refine (congrArg (ev j b) he).trans ?_
    change Finsupp.linearCombination k b
      (Finsupp.mapDomain (A.ι.app (op ⦋j⦌)) (g.hom x : A.toSSet _⦋j⦌ →₀ k)) = 0
    refine (Finsupp.linearCombination_mapDomain _ _ _).trans ?_
    rw [show b ∘ A.ι.app (op ⦋j⦌) = 0 from funext fun t => hb _ t.2,
      Finsupp.linearCombination_zero]
    rfl
  refine ⟨γ₀, ?_, ?_, fun s hs => hι _ _ (PInfty_f_naturality q ι) γ hγA s hs, ?_⟩
  · funext s
    have h₁ := linearCombination_coboundary γ₀ (Finsupp.single s (1 : k))
    rw [Finsupp.linearCombination_single, one_smul] at h₁
    rw [h₁, show Finsupp.linearCombination k γ₀ = ev q γ ∘ₗ P from hev.symm]
    have hP := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((PInfty (X := M)).comm (q + 1) q))
      (Finsupp.single s (1 : k))
    have hP' : P (chainBoundary q (Finsupp.single s (1 : k))) =
        chainBoundary q (((PInfty (X := M)).f (q + 1)).hom (Finsupp.single s (1 : k))) :=
      ((congrArg P (hd q _)).symm.trans hP.symm).trans (hd q _)
    exact (congrArg (ev q γ) hP').trans (hkill _)
  · have hc := (homotopyPInftyToId M).comm q
    rcases q with _ | m
    · refine (Submodule.mem_bot k).2 (funext fun s => sub_eq_zero.2 ?_)
      have hP : P (Finsupp.single s (1 : k)) = Finsupp.single s 1 := by
        change ((PInfty (X := M)).f 0).hom _ = _
        rw [PInfty_f, P_f_0_eq]
        rfl
      change γ s = ev 0 γ (P (Finsupp.single s 1))
      simp [hP, ev]
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hc
      let h : Chains k B m →ₗ[k] Chains k B (m + 1) :=
        ((homotopyPInftyToId M).hom m (m + 1)).hom
      let h' : Chains k B (m + 1) →ₗ[k] Chains k B (m + 1 + 1) :=
        ((homotopyPInftyToId M).hom (m + 1) (m + 1 + 1)).hom
      refine ⟨fun t => -ev (m + 1) γ (h (Finsupp.single t 1)), fun s hs => neg_eq_zero.2
        (hι _ _ (homotopyPToId_hom_naturality ι (m + 2) m) γ hγA s hs), ?_⟩
      have hh : Finsupp.linearCombination k (fun t => -ev (m + 1) γ (h (Finsupp.single t 1))) =
          -(ev (m + 1) γ ∘ₗ h) := Finsupp.lhom_ext' fun t => LinearMap.ext_ring (by simp)
      funext s
      have he : P (Finsupp.single s (1 : k)) = h (chainBoundary m (Finsupp.single s 1)) +
          chainBoundary (m + 1) (h' (Finsupp.single s 1)) + Finsupp.single s 1 := by
        rw [← hd, ← hd]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) (Finsupp.single s (1 : k))
      have hs := linearCombination_coboundary
        (fun t => -ev (m + 1) γ (h (Finsupp.single t 1))) (Finsupp.single s (1 : k))
      rw [Finsupp.linearCombination_single, one_smul, hh, LinearMap.neg_apply,
        LinearMap.comp_apply] at hs
      refine hs.trans ?_
      change _ = γ s - ev (m + 1) γ (P (Finsupp.single s 1))
      rw [he, map_add, map_add, hkill]
      simp [ev]
  · intro m θ hθ τ
    have h := congrArg (fun g => ModuleCat.Hom.hom g (Finsupp.single τ (1 : k)))
      (degeneracy_comp_PInfty M q θ hθ)
    have hmap : (M.map θ.op).hom (Finsupp.single τ (1 : k)) =
        Finsupp.single (B.map θ.op τ) (1 : k) := Finsupp.mapDomain_single
    simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
    change ev q γ (P (Finsupp.single (B.map θ.op τ) 1)) = 0
    rw [← hmap]
    exact (congrArg (ev q γ) h).trans (map_zero _)

/-- The product of a coboundary with a cocycle is a coboundary, with the same support. -/
theorem cup_mem_relCoboundaries {l m N : ℕ} (h : N = l + m + 1) {A : B.Subcomplex}
    {v : B _⦋l⦌ → k} (hv : v ∈ vanishingCochains k A l)
    {a : B _⦋m⦌ → k} (ha : SSet.coboundary a = 0) :
    cup (l + 1) m N (SSet.coboundary v) a ∈ relCoboundaries k A N := by
  subst h
  refine ⟨cup l m (l + m) v a, fun s hs => ?_, ?_⟩
  · rw [cup, cochainCupAux_apply, hv _ (A.map _ hs), map_zero, LinearMap.zero_apply]
  change SSet.coboundary _ = _
  rw [coboundary_cup, ha, cup, cup, map_zero, smul_zero, add_zero]

variable {p : E ⟶ B} {e : E _⦋2⦌ → k} {r : k} {f : B' ⟶ B}
  {T : ∀ n, B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)}

/-- The integral of a cochain vanishing over a subcomplex of the base vanishes on it. -/
theorem IsTransfer.integral_mem_vanishingCochains (hT : IsTransfer p e r f T) {A : B.Subcomplex}
    {n : ℕ} {b : E _⦋n + 2⦌ → k} (hb : b ∈ vanishingCochains k (A.preimage p) (n + 2)) :
    integral (T n) b ∈ vanishingCochains k (A.preimage f) n := by
  intro σ hσ
  rw [integral_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  change _ • b s.1 = 0
  rw [hb _ ?_, smul_zero]
  change p.app _ s.1 ∈ A.obj _
  rw [(mem_over_iff p _ s).1 (hT.mem n σ hs)]
  exact A.map _ hσ

/-- The integral of a coboundary of a cochain vanishing over a subcomplex is one. -/
theorem IsTransfer.integral_mem_relCoboundaries (hT : IsTransfer p e r f T) {A : B.Subcomplex}
    {n : ℕ} {b : E _⦋n + 2⦌ → k} (hb : b ∈ relCoboundaries k (A.preimage p) (n + 2)) :
    integral (T n) b ∈ relCoboundaries k (A.preimage f) n := by
  obtain ⟨v, hv, rfl⟩ := hb
  cases n with
  | zero =>
    exact (Submodule.mem_bot k).2 ((Submodule.mem_bot k).1
      (hT.integral_mem_coboundaries_of_mem (n := 0) (mem_coboundaries_succ.2 ⟨v, rfl⟩)))
  | succ n =>
    exact ⟨integral (T n) v, hT.integral_mem_vanishingCochains hv, hT.coboundary_integral v⟩

/-- The value on `p^* γ ∪ e` of a transfer over a simplex of the dimension of `γ`. -/
theorem IsTransfer.value_cup (hT : IsTransfer p e r f T) (he : SSet.coboundary e = 0) {q : ℕ}
    {γ : B _⦋q⦌ → k}
    (hγ₀ : ∀ {m : ℕ} (θ : ⦋q⦌ ⟶ ⦋m⦌), ¬Mono θ → ∀ τ, γ (B.map θ.op τ) = 0) (σ : B' _⦋q⦌) :
    Finsupp.linearCombination k (cup q 2 (q + 2) (lift (SSet.pullCochain p γ)) (lift e)) (T q σ) =
      γ (f.app _ σ) * r := by
  classical
  rw [← hT.value_topCochain he q σ, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hmem := (over p (f.app _ σ)).map (frontFace q (q + 2)).op (hT.mem q σ hs)
  rw [Set.mem_preimage, mem_over_iff] at hmem
  simp only [cup, cochainCupAux_apply, SSet.pullCochain_apply, smul_eq_mul,
    LinearMap.mul_apply']
  change T q σ s * (γ (p.app _ ((E ⊗ Δ[q] : SSet.{u}).map (frontFace q (q + 2)).op s).1) * _) =
    γ (f.app _ σ) *
      (_ * (topCochain k q ((E ⊗ Δ[q] : SSet.{u}).map (frontFace q (q + 2)).op s).2 * _))
  rw [hmem, topCochain]
  split_ifs with h
  · erw [h, op_id, B.map_id]
    simp only [types_id_apply, one_mul]
    ring
  · have hmono : ¬Mono _ := fun hm => h (@SimplexCategory.eq_id_of_mono _ _ hm)
    erw [hγ₀ _ hmono]
    ring

/-- A cochain of the base times a transfer, pushed to the last face. -/
abbrev cupChain {q : ℕ} (ψ : B' _⦋q⦌ → k)
    (T : ∀ n, B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)) (i : ℕ) :
    B' _⦋q + i⦌ → Chains k (E ⊗ Δ[q + i] : SSet.{u}) (i + 2) := fun σ =>
  ψ (B'.map (frontFace q (q + i)).op σ) •
    chainMap (push E (backFace i (q + i))) (i + 2) (T i (B'.map (backFace i (q + i)).op σ))

/-- The boundary of a cocycle times a transfer is its sum over the faces. -/
theorem IsTransfer.chainBoundary_cupChain (hT : IsTransfer p e r f T) {q : ℕ} {ψ : B' _⦋q⦌ → k}
    (hψ : SSet.coboundary ψ = 0) (i : ℕ) (σ : B' _⦋q + i + 1⦌) :
    chainBoundary (i + 2) (cupChain ψ T (i + 1) σ) = (-1 : ℤ) ^ q • faces (cupChain ψ T i) σ := by
  let N : SSet.{u} := Δ[q + i + 1]
  let α : N _⦋q⦌ → k := fun θ => ψ (B'.map (SSet.stdSimplex.objEquiv θ).op σ)
  let β : N _⦋i⦌ → Chains k (E ⊗ Δ[q + i + 1] : SSet.{u}) (i + 2) := fun θ =>
    chainMap (push E (SSet.stdSimplex.objEquiv θ)) (i + 2)
      (T i (B'.map (SSet.stdSimplex.objEquiv θ).op σ))
  have hα : (fun t => ∑ l : Fin (q + 2), (-1 : ℤ) ^ (l : ℕ) • α (N.δ l t)) = 0 := by
    funext t
    refine Eq.trans ?_ (congrFun hψ (B'.map (SSet.stdSimplex.objEquiv t).op σ))
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    change ψ (B'.map (SimplexCategory.δ l ≫ SSet.stdSimplex.objEquiv t).op σ) = _
    rw [op_comp, B'.map_comp]
    rfl
  have h := AlgebraicTopology.cochainCupAux_leibniz
    (LinearMap.lsmul k (Chains k (E ⊗ Δ[q + i + 1] : SSet.{u}) (i + 2))) q i α β
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  rw [hα, map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_add] at h
  have hl : faces (cupChain ψ T i) σ = ∑ l : Fin (q + i + 2), (-1 : ℤ) ^ (l : ℕ) •
      cochainCupAux (LinearMap.lsmul k _) q i (q + i) α β
        (N.δ l (SSet.stdSimplex.objEquiv.symm (𝟙 _))) := by
    rw [faces_apply]
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    change chainMap (push E (SimplexCategory.δ l)) (i + 2)
        (ψ (B'.map (frontFace q (q + i)).op (B'.map (SimplexCategory.δ l).op σ)) • _) =
      ψ (B'.map (frontFace q (q + i) ≫ SimplexCategory.δ l ≫ 𝟙 _).op σ) •
        chainMap (push E (backFace i (q + i) ≫ SimplexCategory.δ l ≫ 𝟙 _)) (i + 2)
          (T i (B'.map (backFace i (q + i) ≫ SimplexCategory.δ l ≫ 𝟙 _).op σ))
    rw [map_smul, ← chainMap_comp, ← push_comp, Category.comp_id,
      AlgebraicTopology.sset_map_map]
    exact congrArg (fun x => ψ _ • chainMap _ _ (T i x))
      (AlgebraicTopology.sset_map_map B' _ _ σ)
  rw [hl, h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  change chainBoundary (i + 2) (_ • chainMap _ _ _) = ψ (B'.map _ σ) • ∑ l : Fin (i + 2), _
  rw [map_smul, ← chainMap_chainBoundary, hT.boundary, faces_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, ← chainMap_comp, ← push_comp]
  refine congrArg _ ?_
  change _ = chainMap (push E ((SimplexCategory.δ l ≫ backFace (i + 1) (q + i + 1)) ≫ 𝟙 _))
    (i + 2) (T i (B'.map ((SimplexCategory.δ l ≫ backFace (i + 1) (q + i + 1)) ≫ 𝟙 _).op σ))
  rw [Category.comp_id]
  exact congrArg _ (congrArg (T i) (AlgebraicTopology.sset_map_map B' _ _ σ))

/-- **Fillings**: fibre chains with the boundary relations of a transfer and zero over a
subcomplex of the base bound, by chains zero there. -/
theorem exists_filling (hp : IsSurfaceFibration p e) {q : ℕ}
    {D : ∀ i, B' _⦋q + i⦌ → Chains k (E ⊗ Δ[q + i] : SSet.{u}) (i + 2)}
    (hmem : ∀ i σ, D i σ ∈ supp (over p (f.app _ σ)) (i + 2))
    (hD : ∀ i σ, chainBoundary (i + 2) (D (i + 1) σ) = (-1 : ℤ) ^ q • faces (D i) σ)
    (hD₀ : ∀ σ, chainBoundary 1 (D 0 σ) = 0)
    (hval : ∀ σ, Finsupp.linearCombination k (lift e) (D 0 σ) = 0) {A₀ : B'.Subcomplex}
    (hD_zero : ∀ i σ, σ ∈ A₀.obj (op ⦋q + i⦌) → D i σ = 0) :
    ∃ H : ∀ i, B' _⦋q + i⦌ → Chains k (E ⊗ Δ[q + i] : SSet.{u}) (i + 3),
      (∀ σ, chainBoundary 2 (H 0 σ) = D 0 σ) ∧
        (∀ i σ, σ ∈ A₀.obj (op ⦋q + i⦌) → H i σ = 0) ∧
        ∀ i σ,
          chainBoundary (i + 3) (H (i + 1) σ) = D (i + 1) σ - (-1 : ℤ) ^ q • faces (H i) σ := by
  classical
  let P (i : ℕ) (H : B' _⦋q + i⦌ → Chains k (E ⊗ Δ[q + i] : SSet.{u}) (i + 3)) : Prop :=
    (∀ σ, H σ ∈ supp (over p (f.app _ σ)) (i + 3)) ∧
      faces (fun τ => chainBoundary (i + 2) (H τ)) = faces (D i) ∧
      ∀ σ ∈ A₀.obj (op ⦋q + i⦌), H σ = 0
  have hfill₀ : ∀ σ, ∃ d ∈ supp (over p (f.app _ σ)) 3, chainBoundary 2 d = D 0 σ ∧
      (σ ∈ A₀.obj (op ⦋q + 0⦌) → d = 0) := by
    intro σ
    by_cases h : σ ∈ A₀.obj (op ⦋q + 0⦌)
    · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hD_zero 0 σ h], fun _ => rfl⟩
    · obtain ⟨d, hd, hd'⟩ := hp.fill_two (f.app _ σ) _ (hmem 0 σ) (hD₀ σ) (hval σ)
      exact ⟨d, hd, hd', fun h' => absurd h' h⟩
  choose H₀ hH₀mem hH₀ hH₀A using hfill₀
  have step : ∀ i (H : {H // P i H}), ∃ H' : {H // P (i + 1) H}, ∀ σ,
      chainBoundary (i + 3) (H'.1 σ) = D (i + 1) σ - (-1 : ℤ) ^ q • faces H.1 σ := by
    rintro i ⟨H, hHmem, hH, hHA⟩
    have hfill : ∀ σ, ∃ d ∈ supp (over p (f.app _ σ)) (i + 4),
        chainBoundary (i + 3) d = D (i + 1) σ - (-1 : ℤ) ^ q • faces H σ ∧
        (σ ∈ A₀.obj (op ⦋q + (i + 1)⦌) → d = 0) := by
      intro σ
      by_cases h : σ ∈ A₀.obj (op ⦋q + (i + 1)⦌)
      · refine ⟨0, Submodule.zero_mem _, ?_, fun _ => rfl⟩
        rw [map_zero, hD_zero _ σ h, faces_apply, Finset.sum_eq_zero fun l _ => by
          rw [hHA (B'.δ l σ) (A₀.map _ h), map_zero, smul_zero], smul_zero, sub_zero]
      · obtain ⟨d, hd, hd'⟩ := hp.fill (f.app _ σ) (D (i + 1) σ - (-1 : ℤ) ^ q • faces H σ)
          (Submodule.sub_mem _ (hmem (i + 1) σ) (zsmul_mem (faces_mem_over p f hHmem σ) _))
          (by
            rw [map_sub, map_zsmul, hD, chainBoundary_faces]
            erw [hH]
            exact sub_self _)
        exact ⟨d, hd, hd', fun h' => absurd h' h⟩
    choose d hdmem hd hdA using hfill
    refine ⟨⟨d, hdmem, ?_, hdA⟩, hd⟩
    funext σ
    rw [show (fun τ => chainBoundary (i + 3) (d τ)) = D (i + 1) - (-1 : ℤ) ^ q • faces H from
      funext hd, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, faces_faces, smul_zero, sub_zero]
  choose next hnext using step
  let H : ∀ i, {H // P i H} := fun i =>
    Nat.rec ⟨H₀, hH₀mem, congrArg faces (funext hH₀), hH₀A⟩ next i
  exact ⟨fun i => (H i).1, hH₀, fun i => (H i).2.2.2, fun i => hnext i (H i)⟩

/-- **The projection formula** for a cocycle of the base vanishing on degenerate simplices and on
a subcomplex. -/
theorem IsTransfer.integral_cup_of_normalised (hT : IsTransfer p e r f T)
    (hp : IsSurfaceFibration p e) {q j : ℕ} {γ : B _⦋q⦌ → k} (hγ : SSet.coboundary γ = 0)
    (hγ₀ : ∀ {m : ℕ} (θ : ⦋q⦌ ⟶ ⦋m⦌), ¬Mono θ → ∀ τ, γ (B.map θ.op τ) = 0)
    {A₀ : B.Subcomplex} (hγA : γ ∈ vanishingCochains k A₀ q)
    {a : E _⦋j + 2⦌ → k} (ha : SSet.coboundary a = 0) :
    integral (T (q + j)) (cup q (j + 2) (q + (j + 2)) (SSet.pullCochain p γ) a) -
        cup q j (q + j) (SSet.pullCochain f γ) (integral (T j) a) ∈
      relCoboundaries k (A₀.preimage f) (q + j) := by
  classical
  let φ : E _⦋q⦌ → k := SSet.pullCochain p γ
  let ψ : B' _⦋q⦌ → k := SSet.pullCochain f γ
  have hφ : ∀ n, SSet.coboundary (lift (n := n) φ) = 0 := fun n => by
    rw [lift, SSet.coboundary_pullCochain, SSet.coboundary_pullCochain, hγ,
      SSet.pullCochain_zero, SSet.pullCochain_zero]
  let A := cupChain ψ T
  let D : ∀ i, B' _⦋q + i⦌ → Chains k (E ⊗ Δ[q + i] : SSet.{u}) (i + 2) := fun i σ =>
    cap (lift φ) (i + 2) (T (q + i) σ) - A i σ
  have hmem : ∀ i σ, D i σ ∈ supp (over p (f.app _ σ)) (i + 2) := fun i σ =>
    Submodule.sub_mem _ (cap_mem_supp _ (hT.mem _ σ)) (Submodule.smul_mem _ _
      (push_mem_over p _ _ (NatTrans.naturality_apply f (backFace i (q + i)).op σ ▸ hT.mem i _)))
  have hA : ∀ i σ, chainBoundary (i + 2) (A (i + 1) σ) = (-1 : ℤ) ^ q • faces (A i) σ :=
    hT.chainBoundary_cupChain (by rw [SSet.coboundary_pullCochain, hγ, SSet.pullCochain_zero])
  have hD : ∀ i σ, chainBoundary (i + 2) (D (i + 1) σ) = (-1 : ℤ) ^ q • faces (D i) σ := by
    intro i σ
    have hc := chainBoundary_cap (hφ (q + i + 1)) (i + 2) (T (q + i + 1) σ)
    simp only [D]
    rw [map_sub, hA]
    erw [hc, hT.boundary (q + i) σ, cap_faces]
    refine (smul_sub _ _ _).symm.trans (congrArg _ ?_)
    exact (congrFun (map_sub faces _ _) σ).symm
  have hD₀ : ∀ σ, chainBoundary 1 (D 0 σ) = 0 := by
    intro σ
    simp only [D, A, cupChain, map_sub, map_smul, ← chainMap_chainBoundary, hT.cycle, map_zero,
      smul_zero, sub_zero]
    erw [chainBoundary_cap (hφ q) 1 (T q σ)]
    cases q with
    | zero => erw [hT.cycle σ, map_zero, smul_zero]
    | succ l =>
      erw [hT.boundary l σ, cap_faces]
      have hzero : (fun τ => cap (lift φ) 1 (T l τ) : B' _⦋l⦌ → _) = 0 := funext fun τ => by
        refine cap_eq_zero (m := 1) (fun s hs => ?_) (hT.mem l τ)
        change γ (p.app _ s.1) = 0
        rw [(mem_over_iff p _ s).1 hs]
        refine hγ₀ _ (fun hm => ?_) _
        have := @SimplexCategory.len_le_of_mono _ _ _ hm
        simp at this
      rw [hzero, map_zero, Pi.zero_apply, smul_zero]
  have hval : ∀ σ, Finsupp.linearCombination k (lift e) (D 0 σ) = 0 := by
    intro σ
    simp only [D, A, cupChain, map_sub, map_smul]
    rw [value_cap, value_push, hT.value]
    erw [hT.value_cup hp.cocycle hγ₀ σ]
    change γ (f.app _ σ) * r - γ (f.app _ (B'.map (frontFace q (q + 0)).op σ)) • r = 0
    rw [show frontFace q (q + 0) = 𝟙 _ from AlgebraicTopology.simplexHom_ext_val _ _ fun i => by
      rw [AlgebraicTopology.frontFace_val]; exact min_eq_left (Nat.le_of_lt_succ i.isLt)]
    simp
  have hD_zero : ∀ i σ, σ ∈ (A₀.preimage f).obj (op ⦋q + i⦌) → D i σ = 0 := by
    intro i σ hσ
    simp only [D, A, cupChain, ψ, SSet.pullCochain_apply]
    rw [hγA _ ((A₀.preimage f).map _ hσ), zero_smul, sub_zero]
    refine cap_eq_zero (m := i + 2) (fun s hs => ?_) (hT.mem (q + i) σ)
    refine hγA _ ?_
    change p.app _ s.1 ∈ _
    rw [(mem_over_iff p _ s).1 hs]
    exact A₀.map _ hσ
  obtain ⟨H, hH₀, hHA, hnext⟩ := exists_filling hp hmem hD hD₀ hval hD_zero
  have hmain : integral (T (q + j)) (cup q (j + 2) (q + (j + 2)) φ a) -
      cup q j (q + j) ψ (integral (T j) a) =
      fun σ => Finsupp.linearCombination k (lift a) (D j σ) := by
    funext σ
    simp only [D, A, cupChain, map_sub, map_smul, value_cap, value_push, Pi.sub_apply]
    rw [integral_apply, lift]
    erw [pullCochain_cup]
    rfl
  have hzero : ∀ {l i} (c : Chains k (E ⊗ Δ[l] : SSet.{u}) i),
      Finsupp.linearCombination k (lift (0 : E _⦋i⦌ → k)) c = 0 := fun c => by
    rw [show lift (0 : E _⦋_⦌ → k) = 0 from rfl, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  rw [hmain]
  cases j with
  | zero =>
    rw [show (fun σ => Finsupp.linearCombination k (lift a) (D 0 σ)) = 0 from funext fun σ => by
      rw [← hH₀, ← value_coboundary, ha, hzero]; rfl]
    exact Submodule.zero_mem _
  | succ i =>
    refine ⟨(-1 : ℤ) ^ q • fun τ => Finsupp.linearCombination k (lift a) (H i τ),
      fun τ hτ => ?_, funext fun σ => ?_⟩
    · rw [Pi.smul_apply, hHA i τ hτ, map_zero, smul_zero]
    have h := congrArg (Finsupp.linearCombination k (lift a)) (hnext i σ)
    rw [← value_coboundary, ha, hzero, map_sub, map_zsmul, value_faces] at h
    rw [map_zsmul, Pi.smul_apply]
    exact (sub_eq_zero.1 h.symm).symm

/-- **The projection formula with supports**: the coboundary is that of a cochain vanishing on
the subcomplexes on which `γ` vanishes. -/
theorem IsTransfer.integral_cup_rel (hT : IsTransfer p e r f T)
    (hp : IsSurfaceFibration p e) {q j : ℕ} {γ : B _⦋q⦌ → k} (hγ : SSet.coboundary γ = 0)
    {A : B.Subcomplex} (hγA : γ ∈ vanishingCochains k A q)
    {a : E _⦋j + 2⦌ → k} (ha : SSet.coboundary a = 0) :
    integral (T (q + j)) (cup q (j + 2) (q + (j + 2)) (SSet.pullCochain p γ) a) -
        cup q j (q + j) (SSet.pullCochain f γ) (integral (T j) a) ∈
      relCoboundaries k (A.preimage f) (q + j) := by
  obtain ⟨γ₀, hd, hγγ, hγ₀A, hnorm⟩ := exists_cohomologous_normalised hγ hγA
  have h := hT.integral_cup_of_normalised hp hd hnorm hγ₀A ha
  cases q with
  | zero =>
    obtain rfl : γ = γ₀ := sub_eq_zero.1 ((Submodule.mem_bot k).1 hγγ)
    exact h
  | succ l =>
    obtain ⟨v, hvA, hv⟩ := hγγ
    obtain rfl : γ₀ + SSet.coboundary v = γ := by
      rw [show SSet.coboundary v = γ - γ₀ from hv, add_sub_cancel]
    have hi : SSet.coboundary (integral (T j) a) = 0 := by
      rw [hT.coboundary_integral, ha, map_zero]
    have e₁ := hT.integral_mem_relCoboundaries (A := A) (n := l + 1 + j)
      (cup_mem_relCoboundaries (N := l + 1 + (j + 2)) (A := A.preimage p) (by omega)
        (v := SSet.pullCochain p v) (fun s hs => hvA _ hs) ha)
    have e₂ := cup_mem_relCoboundaries (N := l + 1 + j) (A := A.preimage f) (by omega)
      (v := SSet.pullCochain f v) (fun s hs => hvA _ hs) hi
    rw [SSet.coboundary_pullCochain] at e₁ e₂
    convert Submodule.add_mem _ h (Submodule.sub_mem _ e₁ e₂) using 1
    rw [show SSet.pullCochain p (γ₀ + SSet.coboundary v) =
        SSet.pullCochain p γ₀ + SSet.pullCochain p (SSet.coboundary v) from rfl,
      show SSet.pullCochain f (γ₀ + SSet.coboundary v) =
        SSet.pullCochain f γ₀ + SSet.pullCochain f (SSet.coboundary v) from rfl,
      cup, cup, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
    abel

end StableMappingClass.FibreTransfer
