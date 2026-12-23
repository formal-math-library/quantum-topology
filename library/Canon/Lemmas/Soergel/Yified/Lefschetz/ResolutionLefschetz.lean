import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassUniqueness
import Canon.Lemmas.Soergel.Yified.Lefschetz.ResolutionMerged
import Canon.Lemmas.Soergel.Yified.Lefschetz.ResolutionSplit

/-!
# The Lefschetz property of the resolution

The complex of the resolution of a crossing is Lefschetz when the word below is: up to homotopy
its operator does not depend on the class datum, and for the datum with the two points as bases it
is that of the merged, resp. the split, labels of the word.

## Main results

* `Soergel.isLefschetz_resolution`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [Field k] [CharZero k] {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type}
  [AddCommGroup V] [Module k V] {P : ℤ → ℤ → ℤ → Submodule k V} {σ : Equiv.Perm κ}
  {x η : κ → Module.End k V} {d u : Module.End k V}

/-- The operators of two class data on the resolution differ by a graded commutator with the
differential. -/
theorem exists_resolutionClass_homotopy (hxη : ∀ i j, Commute (x i) (η j))
    (hηη : ∀ i j, η i * η j = -(η j * η i))
    (hdη : ∀ i, d * η i + η i * d = x i - x (σ i)) {lo hi : κ} (hne : lo ≠ hi) {ι : Type}
    [Fintype ι] {lab : κ → ι} (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ (σ * Equiv.swap lo hi).SameCycle i j) {G G' : ι → κ → k}
    {A A' : κ → κ → k} (h : IsClassDatum (σ * Equiv.swap lo hi) lab G A)
    (h' : IsClassDatum (σ * Equiv.swap lo hi) lab G' A') :
    ∃ H : Module.End k ((MvPolynomial ι k ⊗[k] V) × (MvPolynomial ι k ⊗[k] V)),
      resolutionClass x η lo hi u G' A' - resolutionClass x η lo hi u G A =
        resolutionDifferential x η lo hi lab d * H +
          H * resolutionDifferential x η lo hi lab d := by
  obtain ⟨H, hH⟩ := exists_classOperator_homotopy hsur hlab
    (x := fun i => (x i).prodMap (x i)) (resolutionXi_mul hηη)
    (coneEnd_mul_resolutionXi hne hxη hdη) (resolutionU η lo hi u) h h'
  let e := prodRight k k (MvPolynomial ι k) V V
  refine ⟨e.toLinearMap ∘ₗ H ∘ₗ e.symm.toLinearMap, LinearMap.ext fun t => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective t
  have hD := fun z => LinearMap.congr_fun
    (prodRight_comp_extensionDifferential x η lo hi lab d) z
  have hF := fun (g : ι → κ → k) (B : κ → κ → k) z => LinearMap.congr_fun
    (prodRight_comp_classOperator x η lo hi u g B) z
  have hw := congrArg e (LinearMap.congr_fun hH w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hD hF
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub, map_add]
    at hw
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e, LinearEquiv.symm_apply_apply, ← hD, ← hF]
  exact hw

/-- The complex of the resolution of a crossing is Lefschetz when the word below is. -/
theorem isLefschetz_resolution
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hxP : ∀ i a j b v, v ∈ P a j b → x i v ∈ P (a + 2) j b)
    (hηP : ∀ i a j b v, v ∈ P a j b → η i v ∈ P (a + 2) j (b - 1))
    (hdP : ∀ a j b v, v ∈ P a j b → d v ∈ P a j (b + 1))
    (huP : ∀ a j b v, v ∈ P a j b → u v ∈ P (a + 4) j (b - 2))
    (hxx : ∀ i j, Commute (x i) (x j)) (hxd : ∀ i, Commute (x i) d)
    (hxη : ∀ i j, Commute (x i) (η j)) (hxu : ∀ i, Commute (x i) u)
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
    {lo hi : κ} (hne : lo ≠ hi) {ι : Type} [Fintype ι] [DecidableEq ι] (lab : κ → ι)
    (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ (σ * Equiv.swap lo hi).SameCycle i j)
    {G : ι → κ → k} {A : κ → κ → k} (hA : IsClassDatum (σ * Equiv.swap lo hi) lab G A) :
    ∃ hc : Commute (resolutionDifferential x η lo hi lab d) (resolutionClass x η lo hi u G A),
      IsLefschetz (OperatorHomology.act _ hc)
        (OperatorHomology.piece (resolutionDifferential x η lo hi lab d) (resolutionPiece P))
        ((Fintype.card ι : ℤ) - Fintype.card κ) := by
  refine ⟨commute_resolution hne hxx hxd hxη hxu huη hηη hdη hdu hA, ?_⟩
  -- bases: `hi` for its label, and `lo` for its own
  let r : ι → κ := Function.update (Function.update (Function.surjInv hsur) (lab hi) hi)
    (lab lo) lo
  have hr : ∀ c, lab (r c) = c := fun c => by
    simp only [r, Function.update_apply]
    split_ifs with h₁ h₂
    exacts [h₁.symm, h₂.symm, Function.surjInv_eq hsur c]
  have hrlo : r (lab lo) = lo := Function.update_self ..
  obtain ⟨A₀, hA₀, hzero, hbase, -⟩ := exists_isClassDatum (k := k) hlab r hr
  have hc₀ := commute_resolution hne hxx hxd hxη hxu huη hηη hdη hdu hA₀
  obtain ⟨H, hH⟩ := exists_resolutionClass_homotopy (u := u) hxη hηη hdη hne hsur hlab
    hA₀ hA
  rw [OperatorHomology.act_eq_of_homotopy _ hc₀ H H hH]
  have hbase' : ∀ {p b}, r (lab b) = p → b ≠ p → A₀ p b = 1 ∧ A₀ b p = 0 := fun hp hb => by
    subst hp
    exact hbase _ _ rfl hb
  by_cases hab : lab lo = lab hi
  · obtain ⟨h₁, h₂⟩ := hbase' (p := lo) (b := hi) (by rw [← hab, hrlo]) hne.symm
    refine isLefschetz_resolution_split hP hxP hηP hdP huP hxx hxd hxη hxu huη hηη hsq hdd hdη hdu
      hLef hne hsur hlab hab hA₀ (by simp only [hrlo]) ?_ ?_ (fun i hi' => ?_) hc₀
    · simp [crossCoeff, h₁, h₂, hne]
      norm_num
    · simp [crossCoeff, h₁, h₂, hne.symm]
    · have hne₁ : i ≠ lo := fun h => hi' (h ▸ rfl)
      have hne₂ : i ≠ hi := fun h => hi' (h ▸ hab.symm)
      simp [crossCoeff, hzero hi i (hab ▸ Ne.symm hi'), hzero i hi (hab ▸ hi'),
        hzero lo i (Ne.symm hi'), hzero i lo hi', hne₁, hne₂]
  · have hrhi : r (lab hi) = hi := by
      simp [r, Ne.symm hab]
    refine isLefschetz_resolution_merged hP hxP hηP hdP hxd hxη huη hηη hsq hdd hdη hdu hLef hne
      hsur hlab hab hA₀ (by simp only [hrlo]) (by simp only [hrhi]) (fun i => ?_) hc₀
    by_cases h₁ : lab i = lab hi
    · have h₂ : lab i ≠ lab lo := h₁ ▸ Ne.symm hab
      rw [if_pos h₁, if_neg h₂, sub_zero]
      rcases eq_or_ne i hi with rfl | h
      · simp [crossCoeff, hzero lo i (Ne.symm h₂), hzero i lo h₂, hne.symm]
      obtain ⟨e₁, e₂⟩ := hbase' (p := hi) (b := i) (by rw [h₁, hrhi]) h
      have h' : i ≠ lo := fun h' => h₂ (congrArg lab h')
      simp [crossCoeff, e₁, e₂, hzero lo i (Ne.symm h₂), hzero i lo h₂, h, h']
    rw [if_neg h₁, zero_sub]
    by_cases h₂ : lab i = lab lo
    · rw [if_pos h₂]
      rcases eq_or_ne i lo with rfl | h
      · simp [crossCoeff, hzero hi i (Ne.symm h₁), hzero i hi h₁, hne]
      obtain ⟨e₁, e₂⟩ := hbase' (p := lo) (b := i) (by rw [h₂, hrlo]) h
      have h' : i ≠ hi := fun h' => h₁ (congrArg lab h')
      simp [crossCoeff, e₁, e₂, hzero hi i (Ne.symm h₁), hzero i hi h₁, h, h']
    · rw [if_neg h₂, neg_zero]
      have h : i ≠ lo := fun h => h₂ (congrArg lab h)
      have h' : i ≠ hi := fun h' => h₁ (congrArg lab h')
      simp [crossCoeff, hzero lo i (Ne.symm h₂), hzero i lo h₂, hzero hi i (Ne.symm h₁),
        hzero i hi h₁, h, h']

end Soergel
