import Canon.Lemmas.Perm.SwapCycles
import Canon.Lemmas.Soergel.Yified.Lefschetz.RenameVariables
import Canon.Lemmas.Soergel.Yified.Lefschetz.ResolutionModule
import Canon.Lemmas.Soergel.Yified.Lefschetz.Transfer

/-!
# The resolution of a crossing of two components

When the labels of the two points differ, the cycles of the points are one cycle of the word, and
the complex of the resolution is equivariantly quasi-isomorphic to that of the word with the two
labels identified.

## Main results

* `Soergel.isLefschetz_resolution_merged`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [AddCommGroup V]
  [Module k V] {P : ℤ → ℤ → ℤ → Submodule k V} {σ : Equiv.Perm κ} {x η : κ → Module.End k V}
  {d u : Module.End k V}

omit [Fintype κ] in
/-- The pieces of the resolution decompose it. -/
theorem isInternal_resolutionPiece {ι : Type}
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) :
    DirectSum.IsInternal fun p : ℤ × ℤ × ℤ =>
      resolutionPiece (ι := ι) P p.1 p.2.1 p.2.2 := by
  simpa [resolutionPiece, sub_eq_add_neg] using Internal.isInternal_prod _ _
    (isInternal_extensionPiece_shift (ι := ι) hP (-1) 1)
    (isInternal_extensionPiece_shift (ι := ι) hP 1 0)

/-- The differential of the resolution has tridegree `(0, 0, 1)`. -/
theorem resolutionDifferential_mem_resolutionPiece {ι : Type}
    (hxP : ∀ i a j b v, v ∈ P a j b → x i v ∈ P (a + 2) j b)
    (hηP : ∀ i a j b v, v ∈ P a j b → η i v ∈ P (a + 2) j (b - 1))
    (hdP : ∀ a j b v, v ∈ P a j b → d v ∈ P a j (b + 1)) (lo hi : κ) (lab : κ → ι) :
    ∀ a j b v, v ∈ resolutionPiece P a j b →
      resolutionDifferential x η lo hi lab d v ∈ resolutionPiece P a j (b + 1) := by
  rintro a j b ⟨v, w⟩ ⟨hv, hw⟩
  have hD := fun (a b : ℤ) (t : MvPolynomial ι k ⊗[k] V)
      (ht : t ∈ extensionPiece (fun a b => P a j b) a b) =>
    extensionDifferential_mem_extensionPiece (lab ∘ Equiv.swap lo hi) (d := d) (η := η)
      (fun a b => hdP a j b) (fun i a b => hηP i a j b) ht
  refine ⟨add_mem ?_ ?_, sub_mem ?_ (hD _ _ _ hw)⟩
  · simpa [add_assoc] using hD _ _ _ hv
  · have h₁ := coeffMulX_mem_extensionPiece (lab lo) hw
    have h₂ := coeffMulX_mem_extensionPiece (lab hi) hw
    simp only [show a + 1 - 2 = a - 1 by ring, show b + 2 = b + 1 + 1 by ring] at h₁ h₂
    exact sub_mem h₁ h₂
  · have h := scalarEnd_mem_extensionPiece (p := 2) (q := 0) (f := x lo - x hi)
      (fun a b v hv => by
        rw [add_zero]; exact sub_mem (hxP lo a j b v hv) (hxP hi a j b v hv)) hv
    rwa [show a - 1 + 2 = a + 1 by ring, add_zero] at h

/-- The Lefschetz property of the resolution when the labels of the points differ and the datum
has the points as bases. -/
theorem isLefschetz_resolution_merged
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hxP : ∀ i a j b v, v ∈ P a j b → x i v ∈ P (a + 2) j b)
    (hηP : ∀ i a j b v, v ∈ P a j b → η i v ∈ P (a + 2) j (b - 1))
    (hdP : ∀ a j b v, v ∈ P a j b → d v ∈ P a j (b + 1))
    (hxd : ∀ i, Commute (x i) d) (hxη : ∀ i j, Commute (x i) (η j))
    (huη : ∀ i, Commute u (η i)) (hηη : ∀ i j, η i * η j = -(η j * η i))
    (hsq : ∀ i, η i * η i = 0) (hdd : d * d = 0)
    (hdη : ∀ i, d * η i + η i * d = x i - x (σ i))
    (hdu : d * u - u * d = ∑ i, (x i + x (σ i)) * η i)
    (hLef : ∀ (ι : Type) [Fintype ι] (lab : κ → ι), Function.Surjective lab →
      (∀ i j, lab i = lab j ↔ σ.SameCycle i j) → ∀ (G : ι → κ → k) (A : κ → κ → k),
      IsClassDatum σ lab G A → ∀ hc : Commute (extensionDifferential lab d η)
        (classOperator x η u G A),
      IsLefschetz (OperatorHomology.act _ hc)
        (OperatorHomology.piece (extensionDifferential lab d η)
          fun a j b => extensionPiece (fun a b => P a j b) a b)
        ((Fintype.card ι : ℤ) - Fintype.card κ))
    {lo hi : κ} (hne : lo ≠ hi) {ι : Type} [Fintype ι] [DecidableEq ι] {lab : κ → ι}
    (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ (σ * Equiv.swap lo hi).SameCycle i j)
    (hab : lab lo ≠ lab hi) {G : ι → κ → k} {A : κ → κ → k}
    (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A)
    (hlo : G (lab lo) = (2 : k) • Pi.single lo 1) (hhi : G (lab hi) = (2 : k) • Pi.single hi 1)
    (hL : ∀ i, crossCoeff lo hi A i =
      (if lab i = lab hi then 1 else 0) - (if lab i = lab lo then 1 else 0))
    (hc : Commute (resolutionDifferential x η lo hi lab d)
      (resolutionClass x η lo hi u G A)) :
    IsLefschetz (OperatorHomology.act _ hc)
      (OperatorHomology.piece (resolutionDifferential x η lo hi lab d) (resolutionPiece P))
      ((Fintype.card ι : ℤ) - Fintype.card κ) := by
  classical
  -- the merged labels
  let q : ι → {c // c ≠ lab hi} := fun c => if h : c = lab hi then ⟨lab lo, hab⟩ else ⟨c, h⟩
  have hq : ∀ c, (q c).1 = if c = lab hi then lab lo else c := fun c => by
    by_cases h : c = lab hi <;> simp [q, h]
  have hqab : q (lab lo) = q (lab hi) := Subtype.ext (by simp [hq])
  have hqρ : ∀ c : {c // c ≠ lab hi}, q c.1 = c := fun c => Subtype.ext (by simp [hq, c.2])
  have hρq : ∀ c, c ≠ lab hi → (q c).1 = c := fun c h => by simp [hq, h]
  have hqs : q ∘ (lab ∘ Equiv.swap lo hi) = q ∘ lab := funext fun i => by
    by_cases h₁ : i = lo
    · simp [h₁, hqab]
    by_cases h₂ : i = hi
    · simp [h₂, hqab]
    · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hlab₁ : ∀ i j, (q ∘ lab) i = (q ∘ lab) j ↔ σ.SameCycle i j := fun i j => by
    have hσ : σ = σ * Equiv.swap lo hi * Equiv.swap lo hi := by
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [hσ, Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle fun h => hab ((hlab lo hi).mpr h)]
    simp only [← hlab, Function.comp_apply, Subtype.ext_iff, hq]
    by_cases hi' : lab i = lab hi <;> by_cases hj' : lab j = lab hi <;>
      simp [hi', hj', hab.symm, eq_comm]
    all_goals grind
  have hsur₁ : Function.Surjective (q ∘ lab) :=
    Function.Surjective.comp (fun c => ⟨c.1, hqρ c⟩) hsur
  let G' : {c // c ≠ lab hi} → κ → k := fun c =>
    if c.1 = lab lo then Pi.single lo 1 + Pi.single hi 1 else G c.1
  set A' : κ → κ → k := fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)
  have hG' : ∀ c, G c - G' (q c) =
      ((if c = lab lo then (1 : k) else 0) - if c = lab hi then 1 else 0) •
        (Pi.single lo 1 - Pi.single hi 1) := fun c => by
    by_cases h₁ : c = lab hi
    · subst h₁
      simp [G', hq, hab.symm, hhi]
      module
    by_cases h₂ : c = lab lo
    · subst h₂
      simp [G', hq, h₁, hlo]
      module
    · simp [G', hq, h₁, h₂]
  have hA₁ : IsClassDatum σ (q ∘ lab) G' A' := fun j => by
    simp only [A', classDatum_swap hne hA, hL]
    rw [show (q ∘ lab) j = q (lab (Equiv.swap lo hi j)) from (congrFun hqs j).symm]
    linear_combination (norm := module) hG' (lab (Equiv.swap lo hi j))
  -- the homotopy that removes the off-diagonal part
  set D := resolutionDifferential x η lo hi lab d
  have hDD : D * D = 0 := resolutionDifferential_mul_self hne hxd hxη hηη hsq hdd hdη
    fun i => (hlab _ _).mpr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ i))
  set D₀ := extensionDifferential (lab ∘ Equiv.swap lo hi) d η
  set X := scalarEnd ι (x lo - x hi)
  set T := coeffDeriv (k := k) V (lab lo) - coeffDeriv (k := k) V (lab hi)
  set F' := classOperator x η u (G' ∘ q) A'
  set F := classOperator x η u G A'
  have hTX : ∀ v, X (T v) = T (X v) := fun v =>
    LinearMap.congr_fun (((commute_coeffEnd_scalarEnd _ _).sub_left
      (commute_coeffEnd_scalarEnd _ _)).eq.symm) v
  have hFF : ∀ v, F v - F' v = T (X v) := fun v => by
    have h := LinearMap.congr_fun (classOperator_sub_classOperator x η u G (G' ∘ q) A') v
    rw [LinearMap.sub_apply, LinearMap.sum_apply, Fintype.sum_eq_add (lab lo) (lab hi) hab
      fun c hc => by simp [hG', hc.1, hc.2]] at h
    simp only [Function.comp_apply, hG', if_neg hab, if_neg hab.symm, if_true, sub_zero, zero_sub,
      neg_smul, one_smul, map_neg, map_sub, Fintype.linearCombination_apply_single,
      Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sub_apply] at h
    simp only [F, F', T, X, LinearMap.sub_apply, map_sub, h]
    abel
  have hTD : ∀ v, T (D₀ v) = D₀ (T v) -
      scalarEnd ι (∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i)) v := fun v => by
    have hsum : ∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i) =
        (∑ i, if lab (Equiv.swap lo hi i) = lab hi then η i else 0) -
          ∑ i, if lab (Equiv.swap lo hi i) = lab lo then η i else 0 := by
      rw [← Equiv.sum_comp (Equiv.swap lo hi)]
      simp [hL, sub_smul, ite_smul, Finset.sum_sub_distrib]
    have h₁ := LinearMap.congr_fun
      (coeffDeriv_mul_extensionDifferential (lab ∘ Equiv.swap lo hi) d η (lab lo)) v
    have h₂ := LinearMap.congr_fun
      (coeffDeriv_mul_extensionDifferential (lab ∘ Equiv.swap lo hi) d η (lab hi)) v
    simp only [Module.End.mul_apply, LinearMap.add_apply, Function.comp_apply] at h₁ h₂
    simp only [T, D₀, LinearMap.sub_apply, map_sub, hsum, h₁, h₂]
    abel
  let H : Module.End k ((MvPolynomial ι k ⊗[k] V) × (MvPolynomial ι k ⊗[k] V)) :=
    LinearMap.prod (T ∘ₗ LinearMap.snd k _ _) 0
  have hH : resolutionClass x η lo hi u G A - F'.prodMap F' = D * H + H * D := by
    refine LinearMap.ext fun z => ?_
    simp only [D, H, resolutionDifferential, resolutionClass, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.mul_apply, LinearMap.prod_apply, Function.prod,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prodMap_apply,
      LinearMap.zero_apply, map_zero, add_zero, sub_zero, Prod.mk_sub_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ ((hFF _).trans (hTX _).symm)
    change F z.1 + _ - F' z.1 = D₀ (T z.2) + T (X z.1 - D₀ z.2)
    rw [map_sub, hTD, add_sub_right_comm, hFF]
    abel
  have hc' : Commute D (F'.prodMap F') := by
    have h : Commute D (D * H + H * D) := by
      rw [commute_iff_eq, mul_add, add_mul, ← mul_assoc, hDD, mul_assoc H, hDD, zero_mul,
        mul_zero, zero_add, add_zero, mul_assoc]
    simpa [← hH] using hc.sub_right h
  rw [OperatorHomology.act_eq_of_homotopy hc hc' H H hH]
  -- the projection onto the merged complex
  set R := LinearMap.rTensor V (MvPolynomial.rename (R := k) q).toLinearMap
  have hexact := exact_coeffMulX_sub_rename (k := k) (V := V) hqab hqρ hρq hab
  have hf : extensionDifferential (q ∘ lab) d η ∘ₗ (R ∘ₗ LinearMap.fst k _ _) =
      (R ∘ₗ LinearMap.fst k _ _) ∘ₗ D := by
    refine LinearMap.ext fun z => ?_
    have h :=
      LinearMap.congr_fun (rename_comp_extensionDifferential q (lab ∘ Equiv.swap lo hi) d η) z.1
    rw [hqs] at h
    simp only [LinearMap.comp_apply] at h
    simp only [D, resolutionDifferential, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.add_apply, LinearMap.snd_apply, map_add,
      R]
    rw [hexact.apply_apply_eq_zero, add_zero]
    exact h.symm
  have hb : Function.Bijective (OperatorHomology.map _ hf) := by
    refine OperatorHomology.bijective_map_of_acyclic hf
      ((surjective_rename_rTensor hqρ).comp LinearMap.fst_surjective) hDD fun v hv hDv => ?_
    obtain ⟨c, hcv⟩ := (hexact v.1).mp hv
    refine ⟨(0, c), by simp, ?_⟩
    have h₁ : D₀ v.1 + (coeffMulX (k := k) V (lab lo) - coeffMulX (k := k) V (lab hi)) v.2 = 0 :=
      congrArg Prod.fst hDv
    rw [← hcv] at h₁
    have hcom : ∀ t, D₀ ((coeffMulX (k := k) V (lab lo) - coeffMulX (k := k) V (lab hi)) t) =
        (coeffMulX (k := k) V (lab lo) - coeffMulX (k := k) V (lab hi)) (D₀ t) := fun t =>
      LinearMap.congr_fun ((commute_coeffMulX_extensionDifferential _ _ _ _).sub_left
        (commute_coeffMulX_extensionDifferential _ _ _ _)).eq.symm t
    rw [hcom, ← map_add] at h₁
    have h₂ := injective_coeffMulX_sub (k := k) (V := V) hab (h₁.trans (map_zero _).symm)
    refine Prod.ext ?_ ?_
    · simp [D, resolutionDifferential, ← hcv]
    · simpa [D, resolutionDifferential, D₀] using (eq_neg_of_add_eq_zero_right h₂).symm
  have hG : Commute (extensionDifferential (q ∘ lab) d η) (classOperator x η u G' A') :=
    (commute_classOperator hxd hxη hηη huη hdη hdu hA₁).symm
  refine (OperatorHomology.isLefschetz_iff_of_bijective
    (Q := fun a j b => extensionPiece (fun a' b' => P a' (j + 0) b') (a + -1) (b + 1))
    (isInternal_resolutionPiece hP) ?_
    (resolutionDifferential_mem_resolutionPiece hxP hηP hdP lo hi lab)
    ?_ ?_ hf hb hc' hG ?_).mpr ?_
  · simpa using isInternal_extensionPiece_shift (ι := {c // c ≠ lab hi}) hP (-1) 1
  · intro a j b v hv
    exact extensionDifferential_mem_extensionPiece _ (fun a b => hdP a (j + 0) b)
      (fun i a b => hηP i a (j + 0) b) hv
  · intro a j b v hv
    simpa [← sub_eq_add_neg] using rename_mem_extensionPiece q hv.1
  · exact LinearMap.ext fun z =>
      (LinearMap.congr_fun (rename_comp_classOperator q x η u G' A') z.1).symm
  · have hcard : (Fintype.card {c // c ≠ lab hi} : ℤ) = Fintype.card ι - 1 := by
      simp [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨lab hi⟩)]
    have h := (hLef _ (q ∘ lab) hsur₁ hlab₁ G' A' hA₁ hG).shift (-1) 0 1
    rw [hcard, show (Fintype.card ι : ℤ) - 1 - Fintype.card κ - (-1) - 2 * 0 =
      Fintype.card ι - Fintype.card κ by ring] at h
    exact h

end Soergel
