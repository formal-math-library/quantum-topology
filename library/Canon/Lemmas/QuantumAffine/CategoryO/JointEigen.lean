import Canon.Lemmas.QuantumAffine.CategoryO.LWeight
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Joint generalised eigenspaces

For commuting endomorphisms of a finite-dimensional complex vector space the dimensions of the
joint generalised eigenspaces add along invariant subspaces, and so depend only on what the
endomorphisms induce on the layers of an invariant filtration.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.finrank_jointEigen_of_filtration`.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

variable {ι W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The joint generalised eigenspace of a family. -/
noncomputable def jointEigen (f : ι → End ℂ W) (χ : ι → ℂ) : Submodule ℂ W :=
  ⨅ i, (f i).maxGenEigenspace (χ i)

/-- The joint generalised eigenspaces of a commuting family are independent. -/
theorem iSupIndep_jointEigen {f : ι → End ℂ W} (hf : ∀ i j, Commute (f i) (f j)) :
    iSupIndep (jointEigen f) :=
  End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j _ =>
    End.mapsTo_maxGenEigenspace_of_comm (hf j i) _

/-- They span in finite dimension. -/
theorem iSup_jointEigen [FiniteDimensional ℂ W] {f : ι → End ℂ W}
    (hf : ∀ i j, Commute (f i) (f j)) : ⨆ χ, jointEigen f χ = ⊤ :=
  End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
    (fun i j _ => End.mapsTo_maxGenEigenspace_of_comm (hf j i) _)
    (fun i => End.iSup_maxGenEigenspace_eq_top (f i))

/-- Generalised eigenvectors for a sum of commuting operators. -/
theorem mem_maxGenEigenspace_add {a b : End ℂ W} (h : Commute a b) {c c' : ℂ} {v : W}
    (hv : v ∈ a.maxGenEigenspace c) (hv' : v ∈ b.maxGenEigenspace c') :
    v ∈ (a + b).maxGenEigenspace (c + c') := by
  rw [End.mem_maxGenEigenspace] at hv hv' ⊢
  obtain ⟨p, hp⟩ := hv
  obtain ⟨p', hp'⟩ := hv'
  set X := a - c • (1 : End ℂ W)
  set Y := b - c' • (1 : End ℂ W)
  have hXY : Commute X Y :=
    (h.sub_left ((Commute.one_left b).smul_left c)).sub_right ((Commute.one_right X).smul_right c')
  refine ⟨p + p', ?_⟩
  rw [show a + b - (c + c') • (1 : End ℂ W) = X + Y by simp only [X, Y, add_smul]; abel,
    hXY.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [← (Nat.cast_commute ((p + p').choose m) (X ^ m * Y ^ (p + p' - m))).eq, End.mul_apply]
  suffices h0 : (X ^ m * Y ^ (p + p' - m)) v = 0 by rw [h0, map_zero]
  rcases le_or_gt p m with hm' | hm'
  · rw [(hXY.pow_pow m _).eq, End.mul_apply, show m = m - p + p by omega, pow_add, End.mul_apply,
      hp, map_zero, map_zero]
  · rw [End.mul_apply, show p + p' - m = p + p' - m - p' + p' by omega, pow_add, End.mul_apply,
      hp', map_zero, map_zero]

/-- Generalised eigenvectors for a product of commuting operators. -/
theorem mem_maxGenEigenspace_mul {a b : End ℂ W} (h : Commute a b) {c c' : ℂ} {v : W}
    (hv : v ∈ a.maxGenEigenspace c) (hv' : v ∈ b.maxGenEigenspace c') :
    v ∈ (a * b).maxGenEigenspace (c * c') := by
  have e : a * b = b * (a - c • 1) + c • b := by
    rw [mul_sub, mul_smul_comm, mul_one, sub_add_cancel, h.eq]
  rw [e, ← zero_add (c * c')]
  refine mem_maxGenEigenspace_add ?_ ?_ ?_
  · refine Commute.smul_right ?_ c
    exact (Commute.refl b).mul_left (h.sub_left ((Commute.one_left b).smul_left c))
  · rw [End.mem_maxGenEigenspace] at hv ⊢
    obtain ⟨p, hp⟩ := hv
    exact ⟨p, by rw [zero_smul, sub_zero,
      ((h.symm.sub_right ((Commute.one_right b).smul_right c))).mul_pow, End.mul_apply, hp,
      map_zero]⟩
  · rw [End.mem_maxGenEigenspace] at hv' ⊢
    obtain ⟨p, hp⟩ := hv'
    refine ⟨p, ?_⟩
    rw [show c • b - (c * c') • (1 : End ℂ W) = c • (b - c' • 1) by rw [smul_sub, smul_smul],
      smul_pow, LinearMap.smul_apply, hp, smul_zero]

/-- Generalised eigenvectors for a finite sum of commuting operators. -/
theorem mem_maxGenEigenspace_sum {κ : Type*} (s : Finset κ) {a : κ → End ℂ W}
    (h : ∀ i ∈ s, ∀ j ∈ s, Commute (a i) (a j)) {c : κ → ℂ} {v : W}
    (hv : ∀ i ∈ s, v ∈ (a i).maxGenEigenspace (c i)) :
    v ∈ (∑ i ∈ s, a i).maxGenEigenspace (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [End.mem_maxGenEigenspace]
    exact ⟨1, by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact mem_maxGenEigenspace_add
      (Commute.sum_right _ _ _ fun j hj =>
        h x (Finset.mem_insert_self x s) j (Finset.mem_insert_of_mem hj))
      (hv x (Finset.mem_insert_self x s))
      (ih (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        fun i hi => hv i (Finset.mem_insert_of_mem hi))

/-- Intertwiners carry joint generalised eigenspaces. -/
theorem map_mem_jointEigen {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {g : W →ₗ[ℂ] W'}
    {f : ι → End ℂ W} {f' : ι → End ℂ W'} (h : ∀ i v, g (f i v) = f' i (g v)) {χ : ι → ℂ} {v : W}
    (hv : v ∈ jointEigen f χ) : g v ∈ jointEigen f' χ := by
  rw [jointEigen, Submodule.mem_iInf] at hv ⊢
  exact fun i => map_mem_maxGenEigenspace (h i) (hv i)

/-- An injective intertwiner reflects them. -/
theorem mem_jointEigen_of_map_mem {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {g : W →ₗ[ℂ] W'}
    (hg : Function.Injective g) {f : ι → End ℂ W} {f' : ι → End ℂ W'}
    (h : ∀ i v, g (f i v) = f' i (g v)) {χ : ι → ℂ} {v : W} (hv : g v ∈ jointEigen f' χ) :
    v ∈ jointEigen f χ := by
  rw [jointEigen, Submodule.mem_iInf] at hv ⊢
  exact fun i => mem_maxGenEigenspace_of_map_mem hg (h i) (hv i)

/-- **Exactness of the joint generalised eigenspaces.** -/
theorem finrank_jointEigen_add [FiniteDimensional ℂ W] {f : ι → End ℂ W}
    (hf : ∀ i j, Commute (f i) (f j)) (F : Submodule ℂ W) (hF : ∀ i, ∀ v ∈ F, f i v ∈ F)
    (χ : ι → ℂ) :
    finrank ℂ (jointEigen f χ) =
      finrank ℂ (jointEigen (fun i => (f i).restrict (hF i)) χ) +
        finrank ℂ (jointEigen (fun i => F.mapQ F (f i) (hF i)) χ) := by
  set fQ : ι → End ℂ (W ⧸ F) := fun i => F.mapQ F (f i) (hF i)
  have hQ : ∀ i j, Commute (fQ i) (fQ j) := fun i j =>
    LinearMap.ext fun x => Submodule.Quotient.induction_on F x fun v =>
      congrArg (Submodule.Quotient.mk (p := F)) (LinearMap.congr_fun (hf i j).eq v)
  have hmap : ∀ χ, (jointEigen f χ).map F.mkQ = jointEigen fQ χ := by
    refine eq_of_le_of_iSup_eq (fun χ => ?_) (iSupIndep_jointEigen hQ) ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact map_mem_jointEigen (g := F.mkQ) (fun i v => rfl) hv
    · rw [← Submodule.map_iSup, iSup_jointEigen hf, Submodule.map_top, Submodule.range_mkQ]
      exact le_top
  set g : jointEigen f χ →ₗ[ℂ] W ⧸ F := F.mkQ ∘ₗ (jointEigen f χ).subtype
  have hrange : LinearMap.range g = jointEigen fQ χ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
  set e : jointEigen (fun i => (f i).restrict (hF i)) χ →ₗ[ℂ] jointEigen f χ :=
    F.subtype.restrict fun v hv => map_mem_jointEigen (g := F.subtype) (fun i v => rfl) hv
  have he : LinearMap.range e = LinearMap.ker g := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨⟨u, hu⟩, h⟩
      rw [← h]
      exact (Submodule.Quotient.mk_eq_zero F).2 u.2
    · intro h
      have hvF : v ∈ F := (Submodule.Quotient.mk_eq_zero F).1 h
      exact ⟨⟨⟨v, hvF⟩, mem_jointEigen_of_map_mem F.injective_subtype (fun i v => rfl) hv⟩, rfl⟩
  have hinj : Function.Injective e := fun a b h =>
    Subtype.ext (F.injective_subtype (congrArg (fun x : jointEigen f χ => (x : W)) h))
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, ← he, LinearMap.finrank_range_of_inj hinj] at h1
  omega

/-- **The dimensions depend on the layers of a filtration only.** -/
theorem finrank_jointEigen_of_filtration {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {f g : ι → End ℂ W} (hf : ∀ i j, Commute (f i) (f j))
    (hg : ∀ i j, Commute (g i) (g j)) (F : ℕ → Submodule ℂ W) (hF0 : F 0 = ⊤) (K : ℕ)
    (hFK : F K = ⊥) (hle : ∀ k, F (k + 1) ≤ F k) (hfF : ∀ i k, ∀ v ∈ F k, f i v ∈ F k)
    (hgF : ∀ i k, ∀ v ∈ F k, g i v ∈ F k)
    (hsub : ∀ i k, ∀ v ∈ F k, f i v - g i v ∈ F (k + 1)) (χ : ι → ℂ) :
    finrank ℂ (jointEigen f χ) = finrank ℂ (jointEigen g χ) := by
  induction K generalizing W with
  | zero =>
    have : Subsingleton W := (Submodule.subsingleton_iff ℂ).1
      (subsingleton_of_bot_eq_top (hFK.symm.trans hF0))
    rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]
  | succ K ih =>
    have hlayer : (fun i => (F 1).mapQ (F 1) (f i) (hfF i 1)) =
        fun i => (F 1).mapQ (F 1) (g i) (hgF i 1) := funext fun i => LinearMap.ext fun x =>
      Submodule.Quotient.induction_on _ x fun v => (Submodule.Quotient.eq _).2
        (hsub i 0 v (hF0 ▸ Submodule.mem_top))
    rw [finrank_jointEigen_add hf (F 1) (hfF · 1), finrank_jointEigen_add hg (F 1) (hgF · 1),
      hlayer]
    congr 1
    refine ih (W := F 1) (fun i j => LinearMap.ext fun v => Subtype.ext
        (LinearMap.congr_fun (hf i j).eq (v : W)))
      (fun i j => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (hg i j).eq (v : W)))
      (fun k => (F (k + 1)).comap (F 1).subtype) ?_ ?_ (fun k => Submodule.comap_mono (hle (k + 1)))
      (fun i k v hv => hfF i (k + 1) v hv) (fun i k v hv => hgF i (k + 1) v hv)
      (fun i k v hv => hsub i (k + 1) v hv)
    · exact Submodule.comap_subtype_self (F 1)
    · rw [hFK, Submodule.comap_bot, Submodule.ker_subtype]

/-- The dimension of an independent sum. -/
theorem finrank_finset_sup {κ : Type*} {p : κ → Submodule ℂ W} [∀ i, FiniteDimensional ℂ (p i)]
    (hp : iSupIndep p) (s : Finset κ) :
    finrank ℂ (s.sup p : Submodule ℂ W) = ∑ i ∈ s, finrank ℂ (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hdis : Disjoint (p x) (s.sup p) := by
      rw [Finset.sup_eq_iSup]
      exact (hp x).mono_right (iSup₂_le fun j hj =>
        le_iSup₂_of_le j (ne_of_mem_of_not_mem hj hx) le_rfl)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (p x) (s.sup p)
    rw [hdis.eq_bot, finrank_bot, add_zero, ih] at h
    rw [Finset.sup_insert, Finset.sum_insert hx]
    exact h

/-- The joint generalised eigenspace inside an invariant subspace. -/
theorem finrank_inf_jointEigen {f : ι → End ℂ W} (P : Submodule ℂ W)
    (hP : ∀ i, ∀ v ∈ P, f i v ∈ P) (χ : ι → ℂ) :
    finrank ℂ (P ⊓ jointEigen f χ : Submodule ℂ W) =
      finrank ℂ (jointEigen (fun i => (f i).restrict (hP i)) χ) := by
  set Q : Submodule ℂ P := jointEigen (fun i => (f i).restrict (hP i)) χ
  have h : P ⊓ jointEigen f χ = Q.map P.subtype := by
    refine le_antisymm ?_ ?_
    · rintro v ⟨hv, hv'⟩
      exact ⟨⟨v, hv⟩, mem_jointEigen_of_map_mem (g := P.subtype) P.injective_subtype
        (f' := f) (fun i v => rfl) hv', rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v.2, map_mem_jointEigen (g := P.subtype) (f' := f) (fun i v => rfl) hv⟩
  rw [h]
  exact Submodule.finrank_map_subtype_eq P Q

/-- An independent family inside a subspace of finite dimension is mostly zero. -/
theorem finite_ne_bot_of_le {κ : Type*} {p : κ → Submodule ℂ W} (hp : iSupIndep p)
    (P : Submodule ℂ W) [FiniteDimensional ℂ P] (hle : ∀ a, p a ≤ P) : {a | p a ≠ ⊥}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank ℂ P + 1)
  have : ∀ a, FiniteDimensional ℂ (p a) := fun a => Submodule.finiteDimensional_of_le (hle a)
  have h := Submodule.finrank_mono (Finset.sup_le (s := s) fun a _ => hle a)
  rw [finrank_finset_sup hp] at h
  have h1 : ∑ _a ∈ s, 1 ≤ ∑ a ∈ s, finrank ℂ (p a) := Finset.sum_le_sum fun a ha =>
    Nat.one_le_iff_ne_zero.2 fun h0 => hs ha (Submodule.finrank_eq_zero.1 h0)
  rw [Finset.sum_const, smul_eq_mul, mul_one, hcard] at h1
  omega

end QuantumGroup.QuantumAffine.CategoryO
