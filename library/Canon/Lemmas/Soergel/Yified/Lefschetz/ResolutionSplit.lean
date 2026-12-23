import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassUniqueness
import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingLift
import Canon.Lemmas.Soergel.Yified.Lefschetz.KoszulComplex
import Canon.Lemmas.Soergel.Yified.Lefschetz.ResolutionMerged

/-!
# The resolution of a crossing of one component with itself

When the labels of the two points agree, their cycle falls into two cycles of the word, and the
complex of the resolution is the quotient of the Koszul complex of the difference of the two
variables `y` and of `x lo - x hi` on the complex of the word with the two labels. That complex is
an iterated cone on the complex, its doublet and the complex again.

## Main results

* `Soergel.exists_splitLabels`: the labels and the datum of the word.
* `Soergel.isLefschetz_resolution_split`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [AddCommGroup V]
  [Module k V] {P : ℤ → ℤ → ℤ → Submodule k V} {σ : Equiv.Perm κ} {x η : κ → Module.End k V}
  {d u : Module.End k V}

/-- The labels of the two cycles of the word when the labels of the two points agree, and the
datum of the word. -/
theorem exists_splitLabels {lo hi : κ} (hne : lo ≠ hi) {ι : Type} [DecidableEq ι] {lab : κ → ι}
    (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ (σ * Equiv.swap lo hi).SameCycle i j)
    (hab : lab lo = lab hi) {G : ι → κ → k} {A : κ → κ → k}
    (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A)
    (hlo : G (lab lo) = (2 : k) • Pi.single lo 1)
    (hℓlo : crossCoeff lo hi A lo = -2) (hℓhi : crossCoeff lo hi A hi = 0)
    (hℓ : ∀ i, lab i ≠ lab lo → crossCoeff lo hi A i = 0) :
    ∃ lab₂ : κ → Option ι, Function.Surjective lab₂ ∧
      (∀ i j, lab₂ i = lab₂ j ↔ σ.SameCycle i j) ∧
      ((fun o => o.getD (lab lo)) ∘ lab₂ = lab) ∧ lab ∘ Equiv.swap lo hi = lab ∧
      (∀ j, crossCoeff lo hi A (Equiv.swap lo hi j) = if lab₂ j = none then -2 else 0) ∧
      IsClassDatum σ lab₂ (fun o => o.elim ((2 : k) • Pi.single hi 1) G)
        (fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)) := by
  classical
  -- the two cycles of the word
  have hns : ¬σ.SameCycle lo hi := by
    have h := Equiv.Perm.not_sameCycle_mul_swap_self_of_sameCycle hne ((hlab lo hi).mp hab)
    rwa [mul_assoc, Equiv.swap_mul_self, mul_one] at h
  have hmer := fun i j => (hlab i j).trans
    (Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle hns i j)
  let lab₂ : κ → Option ι := fun i => if σ.SameCycle hi i then none else some (lab i)
  let q : Option ι → ι := fun o => o.getD (lab lo)
  have hq₂ : q ∘ lab₂ = lab := funext fun i => by
    by_cases h : σ.SameCycle hi i
    · simpa [q, lab₂, h, hab] using (hmer hi i).mpr (Or.inl h)
    · simp [q, lab₂, h]
  have hlabs : lab ∘ Equiv.swap lo hi = lab := funext fun i => by
    rcases eq_or_ne i lo with rfl | h₁
    · simp [hab]
    rcases eq_or_ne i hi with rfl | h₂
    · simp [hab]
    · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hlab₂ : ∀ i j, lab₂ i = lab₂ j ↔ σ.SameCycle i j := fun i j => by
    by_cases hi' : σ.SameCycle hi i <;> by_cases hj' : σ.SameCycle hi j <;>
      simp only [lab₂, hi', hj', if_true, if_false, Option.some_inj, reduceCtorEq, false_iff,
        true_iff]
    · exact hi'.symm.trans hj'
    · exact fun h => hj' (hi'.trans h)
    · exact fun h => hi' (hj'.trans h.symm)
    · rw [hmer]
      refine ⟨fun h => ?_, Or.inl⟩
      rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hj'
      · exact absurd h.symm hi'
  have hsur₂ : Function.Surjective lab₂ := by
    rintro (_ | c)
    · exact ⟨hi, by simp [lab₂, Equiv.Perm.SameCycle.refl]⟩
    obtain ⟨i, rfl⟩ := hsur c
    by_cases h : σ.SameCycle hi i
    · exact ⟨lo, by rw [show lab₂ lo = some (lab lo) from if_neg fun h' => hns h'.symm, hab,
        (hmer hi i).mpr (Or.inl h)]⟩
    · exact ⟨i, by simp [lab₂, h]⟩
  -- the coefficients of the off-diagonal part
  have hℓσ : ∀ {a b : κ}, σ.SameCycle a b → crossCoeff lo hi A (Equiv.swap lo hi a) =
      crossCoeff lo hi A (Equiv.swap lo hi b) := fun h =>
    eq_of_sum_smul_stepForm_eq_zero
      ((sum_crossCoeff_smul_stepForm hne hA).trans (by rw [hab, sub_self])) h
  have hℓs : ∀ j, crossCoeff lo hi A (Equiv.swap lo hi j) = if lab₂ j = none then -2 else 0 :=
    fun j => by
      by_cases h : σ.SameCycle hi j
      · simp [lab₂, h, ← hℓσ h, hℓlo]
      simp only [lab₂, h, if_false, reduceCtorEq]
      by_cases h' : σ.SameCycle lo j
      · rw [← hℓσ h', Equiv.swap_apply_left, hℓhi]
      refine hℓ _ ?_
      rw [← Function.comp_apply (f := lab), hlabs]
      intro hj
      rcases (hmer j lo).mp hj with h₁ | ⟨-, h₁⟩ | ⟨h₁, -⟩
      exacts [h' h₁.symm, hns h₁.symm, h h₁.symm]
  -- the datum of the word
  let G₂ : Option ι → κ → k := fun o => o.elim ((2 : k) • Pi.single hi 1) G
  set A' : κ → κ → k := fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)
  have hA₂ : IsClassDatum σ lab₂ G₂ A' := fun j => by
    simp only [A', classDatum_swap hne hA, hℓs]
    rw [← Function.comp_apply (f := lab), hlabs]
    by_cases h : σ.SameCycle hi j
    · have hj : lab j = lab lo := hab ▸ ((hmer hi j).mpr (Or.inl h)).symm
      simp only [lab₂, G₂, h, if_true, Option.elim, hj, hlo]
      module
    · simp [lab₂, G₂, h]
  exact ⟨lab₂, hsur₂, hlab₂, hq₂, hlabs, hℓs, hA₂⟩

variable [CharZero k]

/-- The Lefschetz property of the resolution when the labels of the points agree and the datum
has the first point as base. -/
theorem isLefschetz_resolution_split
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hxP : ∀ i a j b v, v ∈ P a j b → x i v ∈ P (a + 2) j b)
    (hηP : ∀ i a j b v, v ∈ P a j b → η i v ∈ P (a + 2) j (b - 1))
    (hdP : ∀ a j b v, v ∈ P a j b → d v ∈ P a j (b + 1))
    (huP : ∀ a j b v, v ∈ P a j b → u v ∈ P (a + 4) j (b - 2))
    (hxx : ∀ i j, Commute (x i) (x j))
    (hxd : ∀ i, Commute (x i) d) (hxη : ∀ i j, Commute (x i) (η j))
    (hxu : ∀ i, Commute (x i) u)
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
    (hab : lab lo = lab hi) {G : ι → κ → k} {A : κ → κ → k}
    (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A)
    (hlo : G (lab lo) = (2 : k) • Pi.single lo 1)
    (hℓlo : crossCoeff lo hi A lo = -2) (hℓhi : crossCoeff lo hi A hi = 0)
    (hℓ : ∀ i, lab i ≠ lab lo → crossCoeff lo hi A i = 0)
    (hc : Commute (resolutionDifferential x η lo hi lab d)
      (resolutionClass x η lo hi u G A)) :
    IsLefschetz (OperatorHomology.act _ hc)
      (OperatorHomology.piece (resolutionDifferential x η lo hi lab d) (resolutionPiece P))
      ((Fintype.card ι : ℤ) - Fintype.card κ) := by
  classical
  obtain ⟨lab₂, hsur₂, hlab₂, hq₂, hlabs, hℓs, hA₂⟩ :=
    exists_splitLabels hne hsur hlab hab hA hlo hℓlo hℓhi hℓ
  let q : Option ι → ι := fun o => o.getD (lab lo)
  let G₂ : Option ι → κ → k := fun o => o.elim ((2 : k) • Pi.single hi 1) G
  set A' : κ → κ → k := fun a b => A (Equiv.swap lo hi a) (Equiv.swap lo hi b)
  set D := extensionDifferential lab₂ d η
  set δ := coeffMulX (k := k) V (some (lab lo)) - coeffMulX (k := k) V none
  set X := scalarEnd (Option ι) (x lo - x hi)
  set F := classOperator x η u G₂ A'
  set T : Module.End k (MvPolynomial (Option ι) k ⊗[k] V) := (2 : k) • coeffDeriv V none
  set L := scalarEnd (Option ι) (∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i))
  set R := LinearMap.rTensor V (MvPolynomial.rename (R := k) q).toLinearMap
  -- the relations of these operators
  have hcD : Commute D F := (commute_classOperator hxd hxη hηη huη hdη hdu hA₂).symm
  have hDD : ∀ v, D (D v) = 0 := fun v => LinearMap.congr_fun
    (extensionDifferential_mul_self_eq_zero hdη hdd hsq hηη
      fun i => (hlab₂ _ _).mpr (Equiv.Perm.sameCycle_apply_left.mpr
        (Equiv.Perm.SameCycle.refl _ i))) v
  have hDδ : ∀ v, D (δ v) = δ (D v) := fun v =>
    LinearMap.congr_fun ((commute_coeffMulX_extensionDifferential _ _ _ _).sub_left
      (commute_coeffMulX_extensionDifferential _ _ _ _)).eq.symm v
  have hDX : ∀ v, D (X v) = X (D v) := fun v =>
    LinearMap.congr_fun (commute_scalarEnd_extensionDifferential ((hxd lo).sub_left (hxd hi))
      (fun i => (hxη lo i).sub_left (hxη hi i)) lab₂).eq.symm v
  have hδX : ∀ v, δ (X v) = X (δ v) := fun v =>
    LinearMap.congr_fun ((commute_coeffEnd_scalarEnd _ _).sub_left
      (commute_coeffEnd_scalarEnd _ _)).eq v
  have hTX : ∀ v, X (T v) = T (X v) := fun v =>
    LinearMap.congr_fun ((commute_coeffEnd_scalarEnd _ _).symm.smul_right _).eq v
  have hsome : G₂ (some (lab lo)) = (2 : k) • Pi.single lo 1 := hlo
  have hnone : G₂ none = (2 : k) • Pi.single hi 1 := rfl
  have hFF : ∀ v, classOperator x η u (G ∘ q) A' v = F v + T (X v) := fun v => by
    have h := LinearMap.congr_fun (classOperator_sub_classOperator x η u (G ∘ q) G₂ A') v
    rw [LinearMap.sub_apply, LinearMap.sum_apply, Fintype.sum_eq_single none fun o ho => by
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp ho
      simp [G₂, q], hnone, show (G ∘ q) none = (2 : k) • Pi.single lo 1 from hlo] at h
    simp only [map_sub, map_smul, Fintype.linearCombination_apply_single, one_smul,
      Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h
    rw [sub_eq_iff_eq_add'.mp h]
    simp only [F, T, X, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
  have hXF : ∀ v, F (X v) = X (F v) := fun v => by
    have hx : ∀ p, Commute (x p) (u + quadraticPart η A') := fun p =>
      (hxu p).add_right (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
        ((hxη p a).mul_right (hxη p b)).smul_right _)
    have hXG : ∀ p g, Commute (x p) (Fintype.linearCombination k x g) := fun p g => by
      rw [Fintype.linearCombination_apply]
      exact Commute.sum_right _ _ _ fun i _ => (hxx p i).smul_right _
    refine (LinearMap.congr_fun (?_ : Commute X F).eq v).symm
    exact Commute.add_right (Commute.sum_right _ _ _ fun o _ =>
        ((commute_coeffEnd_scalarEnd _ _).symm.mul_right
          (((hXG lo _).sub_left (hXG hi _)).map _)))
      (((hx lo).sub_left (hx hi)).map _)
  have hFδ : ∀ v, F (δ v) = δ (F v) + (2 : k) • X v := fun v => by
    have h₁ := LinearMap.congr_fun
      (classOperator_mul_coeffMulX x η u G₂ A' (some (lab lo))) v
    have h₂ := LinearMap.congr_fun (classOperator_mul_coeffMulX x η u G₂ A' none) v
    rw [hsome] at h₁
    rw [hnone] at h₂
    simp only [Module.End.mul_apply, LinearMap.add_apply, map_smul,
      Fintype.linearCombination_apply_single, one_smul, LinearMap.smul_apply] at h₁ h₂
    simp only [F, δ, X, LinearMap.sub_apply, map_sub, h₁, h₂, smul_sub]
    abel
  have hTδ : ∀ v, T (δ v) = δ (T v) - (2 : k) • v := fun v => by
    have h₁ := LinearMap.congr_fun
      (coeffDeriv_mul_coeffMulX (k := k) (V := V) none (some (lab lo))) v
    have h₂ := LinearMap.congr_fun
      (coeffDeriv_mul_coeffMulX (k := k) (V := V) (none : Option ι) none) v
    simp only [Module.End.mul_apply, LinearMap.add_apply, reduceCtorEq, if_false, if_true,
      add_zero, Module.End.one_apply] at h₁ h₂
    simp only [T, δ, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h₁, h₂]
    module
  have hTD : ∀ v, T (D v) = D (T v) - L v := fun v => by
    have hsum : ∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i) =
        (-2 : k) • ∑ i, if lab₂ i = none then η i else 0 := by
      rw [← Equiv.sum_comp (Equiv.swap lo hi), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [hℓs]
    have h := LinearMap.congr_fun (coeffDeriv_mul_extensionDifferential lab₂ d η none) v
    simp only [Module.End.mul_apply, LinearMap.add_apply] at h
    simp only [T, D, L, hsum, LinearMap.smul_apply, map_smul, h]
    module
  -- the projection
  have hexact := exact_coeffMulX_sub_rename (k := k) (V := V) (q := q) (ρ := some)
    (a := some (lab lo)) (b := none) rfl (fun _ => rfl)
    (fun o ho => by obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp ho; rfl)
    (Option.some_ne_none (lab lo))
  have hRD : ∀ v, R (D v) = extensionDifferential (lab ∘ Equiv.swap lo hi) d η (R v) := fun v => by
    have h := LinearMap.congr_fun (rename_comp_extensionDifferential q lab₂ d η) v
    rw [hq₂] at h
    rw [hlabs]
    exact h
  have hRs : ∀ (f : Module.End k V) v, R (scalarEnd (Option ι) f v) = scalarEnd ι f (R v) :=
    fun f v => LinearMap.congr_fun (rename_comp_scalarEnd q f) v
  have hRF : ∀ v, R (F v + T (X v)) = classOperator x η u G A' (R v) := fun v => by
    rw [← hFF]
    exact LinearMap.congr_fun (rename_comp_classOperator q x η u G A') v
  have hLC := hLef (Option ι) lab₂ hsur₂ hlab₂ G₂ A' hA₂ hcD
  have hγ : (Fintype.card ι : ℤ) - Fintype.card κ =
      (Fintype.card (Option ι) : ℤ) - Fintype.card κ - 1 := by
    rw [Fintype.card_option]
    push_cast
    ring
  rw [hγ]
  refine isLefschetz_of_koszul
    (P := fun a j b => extensionPiece (ι := Option ι) (fun a b => P a j b) a b)
    (Q := fun a j b => extensionPiece (ι := ι) (fun a b => P a j b) a b)
    (D := D) (F := F) (δ := δ) (X := X) (T := T) (L := L) (R := R)
    (D' := extensionDifferential (lab ∘ Equiv.swap lo hi) d η)
    (X' := scalarEnd ι (x lo - x hi)) (F' := classOperator x η u G A')
    (L' := scalarEnd ι (∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i)))
    (E := resolutionDifferential x η lo hi lab d) (G := resolutionClass x η lo hi u G A)
    (isInternal_extensionPiece' hP) (isInternal_extensionPiece' hP)
    (fun a j b v hv => extensionDifferential_mem_extensionPiece lab₂ (fun a b => hdP a j b)
      (fun i a b => hηP i a j b) hv)
    (fun a j b v hv => classOperator_mem_extensionPiece (fun i a b => hxP i a j b)
      (fun i a b => hηP i a j b) (fun a b => huP a j b) G₂ A' hv)
    (fun a j b v hv => scalarEnd_sub_mem_extensionPiece hxP lo hi hv)
    (fun a j b v hv =>
      sub_mem (coeffMulX_mem_extensionPiece _ hv) (coeffMulX_mem_extensionPiece _ hv))
    (fun a j b v hv => rename_mem_extensionPiece q hv)
    hDD hDδ hDX hδX hTX hXF hFδ hTδ hTD hexact
    (injective_coeffMulX_sub (Option.some_ne_none (lab lo)))
    (surjective_rename_rTensor (ρ := some) fun _ => rfl) hRD (hRs (x lo - x hi)) hRF
    (hRs (∑ i, crossCoeff lo hi A i • η (Equiv.swap lo hi i)))
    (fun z => by simp [resolutionDifferential, hab]) (fun z => rfl)
    (resolutionDifferential_mem_resolutionPiece hxP hηP hdP lo hi lab) hcD hLC hc

end Soergel
