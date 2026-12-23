/-
The common axis of the planes crossing a given plane.
-/
import Canon.Lemmas.TorusTheorem.Crossing

/-!
# The common axis of the planes crossing a plane

The stabiliser of a crossing pair of planes fixes every plane crossing one of them, so all pairs
through one plane have one stabiliser. It contains an element of infinite order that is carried
to itself or its inverse by every element normalising the stabiliser.
-/

open Set
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- Of a set and its other side at most one has its part inside `Z` comparable with that of `D`. -/
theorem Crosses.not_comparable_compl {Z D E : Set W} (hD : Crosses Z D) (hE : Crosses Z E)
    (h : Z ∩ D ⊆ E ∨ Z ∩ E ⊆ D) : ¬ (Z ∩ D ⊆ Eᶜ ∨ Z ∩ Eᶜ ⊆ D) := by
  rintro (h' | h') <;> rcases h with h | h
  · obtain ⟨w, hw⟩ := hD.1
    exact h' hw (h hw)
  · obtain ⟨w, hw⟩ := hE.1
    exact h' ⟨hw.1, h hw⟩ hw.2
  · obtain ⟨w, hw⟩ := hE.2.1
    exact hw.2 (h ⟨hw.1, h' ⟨hw.1, hw.2⟩⟩)
  · obtain ⟨w, hw, hwD⟩ := hD.2.1
    exact hwD ((em (w ∈ E)).elim (fun e => h ⟨hw, e⟩) fun e => h' ⟨hw, e⟩)

namespace IsPlane

variable {A B B' : Subgroup G} {Z D E : Set W} (hP : IsPlaneSystem G W)
include hP

/-- All planes crossing `Z` have one axis in the group of `Z`. -/
theorem exists_axis (h : IsPlane A Z) (hD : IsPlane B D) (hX : Crosses Z D) :
    ∃ F : Frame A, ∀ {B' : Subgroup G} {E : Set W}, IsPlane B' E → Crosses Z E →
      A ⊓ B' ≤ Subgroup.zpowers F.a ∧ (∃ n : ℤ, n ≠ 0 ∧ F.a ^ n ∈ A ⊓ B') ∧
        ((F.EndIn E ∧ F.flip.EndIn Eᶜ) ∨ (F.EndIn Eᶜ ∧ F.flip.EndIn E)) := by
  obtain ⟨F, m, hm, hmc, hle, h₁, h₂⟩ := h.exists_frame_of_crosses hP hD hX
  refine ⟨F, fun hE hXE => ?_⟩
  have := h.inf_le_zpowers_of_crosses hP hD hE hXE F hm hmc hle h₁ h₂
  exact ⟨this, h.endIn_of_crosses hP hE hXE F this⟩

/-- An element fixing a crossing pair fixes the part inside the first plane of every plane
crossing it. -/
theorem smul_inter_eq (h : IsPlane A Z) (hD : IsPlane B D) (hE : IsPlane B' E)
    (hXD : Crosses Z D) (hXE : Crosses Z E) {x : G} (hxZ : x • Z = Z) (hxD : x • D = D) :
    x • (Z ∩ E) = Z ∩ E := by
  obtain ⟨F, hF⟩ := h.exists_axis hP hD hXD
  -- turn both planes so that their ends lie on the same sides
  wlog hD₁ : F.EndIn D ∧ F.flip.EndIn Dᶜ generalizing D B
  · obtain ⟨-, -, h' | h'⟩ := hF hD hXD
    · exact absurd h' hD₁
    · exact this hD.compl hXD.compl_right (by rw [smul_set_compl, hxD]) ⟨h'.1, by simpa using h'.2⟩
  wlog hE₁ : F.EndIn E ∧ F.flip.EndIn Eᶜ generalizing E B'
  · obtain ⟨-, -, h' | h'⟩ := hF hE hXE
    · exact absurd h' hE₁
    · have := this hE.compl hXE.compl_right ⟨h'.1, by simpa using h'.2⟩
      have hsd : Z ∩ E = Z \ (Z ∩ Eᶜ) := by ext w; simp
      rw [hsd, smul_set_sdiff, this, hxZ]
  obtain ⟨hleD, ⟨m, hm, hmD⟩, -⟩ := hF hD hXD
  obtain ⟨hleE, ⟨n, hn, hnE⟩, -⟩ := hF hE hXE
  have hxE : IsPlane (B'.map (MulAut.conj x).toMonoidHom) (x • E) := hE.smul x
  have hXxE : Crosses Z (x • E) := by simpa [hxZ] using hXE.smul x
  obtain ⟨hlex, ⟨l, hl, hlx⟩, hendx⟩ := hF hxE hXxE
  have hxS : x • (Z ∩ E) = Z ∩ x • E := by rw [smul_set_inter, hxZ]
  have hmn : ∀ {k j : ℤ} {S : Subgroup G}, F.a ^ k ∈ S → F.a ^ (k * j) ∈ S := fun {k j S} h => by
    rw [zpow_mul]; exact S.zpow_mem h j
  have hcomp : Z ∩ D ⊆ E ∨ Z ∩ E ⊆ D := h.subset_or_subset_of_endIn hP hD hE hXD hXE F
    (mul_ne_zero hm hn) (hmn hmD) (mul_comm m n ▸ hmn hnE) hleD hleE hD₁.1 hD₁.2 hE₁.1 hE₁.2
  have hcomp' : Z ∩ D ⊆ x • E ∨ Z ∩ x • E ⊆ D := by
    rw [← hxZ, ← hxD, ← smul_set_inter, ← smul_set_inter, smul_set_subset_smul_set_iff,
      smul_set_subset_smul_set_iff]
    exact hcomp
  have hx₁ : F.EndIn (x • E) ∧ F.flip.EndIn (x • E)ᶜ := hendx.resolve_right fun h' =>
    hXD.not_comparable_compl hXxE hcomp' (h.subset_or_subset_of_endIn hP hD hxE.compl hXD
      hXxE.compl_right F (mul_ne_zero hm hl) (hmn hmD) (mul_comm m l ▸ hmn hlx) hleD hlex
      hD₁.1 hD₁.2 h'.1 (by simpa using h'.2))
  have hS : Z ∩ E ⊆ x • (Z ∩ E) ∨ x • (Z ∩ E) ⊆ Z ∩ E := by
    rw [hxS]
    exact (h.subset_or_subset_of_endIn hP hE hxE hXE hXxE F (mul_ne_zero hn hl) (hmn hnE)
      (mul_comm n l ▸ hmn hlx) hleE hlex hE₁.1 hE₁.2 hx₁.1 hx₁.2).imp
      (subset_inter inter_subset_left) (subset_inter inter_subset_left)
  -- a power of `x` lies in all three groups
  obtain ⟨p, hp, -, hpA⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero h.relIndex_stabilizer_ne_zero
      (⟨x, hxZ⟩ : MulAction.stabilizer G Z)
  obtain ⟨q, hq, -, hqB⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hD.relIndex_stabilizer_ne_zero
      (⟨x ^ p, Subgroup.pow_mem _ (show x ∈ MulAction.stabilizer G D from hxD) p⟩ :
        MulAction.stabilizer G D)
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hleD
    ⟨A.pow_mem (show x ^ p ∈ A by simpa [Subgroup.mem_subgroupOf] using hpA) q,
      show (x ^ p) ^ q ∈ B by simpa [Subgroup.mem_subgroupOf] using hqB⟩)
  have hk : x ^ (p * q * n.natAbs) • (Z ∩ E) = Z ∩ E := by
    have hAB : x ^ (p * q * n.natAbs) ∈ A ⊓ B' := by
      rw [pow_mul, pow_mul, ← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      refine Subgroup.zpow_mem _ ?_ i
      rcases n.natAbs_eq with e | e
      · rw [← e]; exact hnE
      · rw [show (n.natAbs : ℤ) = -n by omega, zpow_neg]; exact inv_mem hnE
    rw [smul_set_inter, h.isCut.smul_eq hAB.1, hE.isCut.smul_eq hAB.2]
  have hne : p * q * n.natAbs ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (Int.natAbs_ne_zero.2 hn)
  rcases hS with hS | hS
  · exact smul_eq_of_subset_smul hne hS hk
  · have := smul_eq_of_subset_smul (S := Z ∩ E) (x := x⁻¹) hne
      (by rwa [← smul_set_subset_smul_set_iff (a := x), smul_inv_smul])
      (by rw [inv_pow, inv_smul_eq_iff, hk])
    exact (inv_smul_eq_iff.1 this).symm

/-- An element fixing a crossing pair fixes every plane crossing the first plane. -/
theorem smul_eq_of_crosses (h : IsPlane A Z) (hD : IsPlane B D) (hE : IsPlane B' E)
    (hXD : Crosses Z D) (hXE : Crosses Z E) {x : G} (hxZ : x • Z = Z) (hxD : x • D = D) :
    x • E = E := by
  have h₁ := h.smul_inter_eq hP hD hE hXD hXE hxZ hxD
  have h₂ := h.compl.smul_inter_eq hP hD hE hXD.symm.compl_right.symm hXE.symm.compl_right.symm
    (by rw [smul_set_compl, hxZ]) hxD
  conv_rhs => rw [← inter_union_compl E Z, inter_comm E, inter_comm E]
  rw [← h₁, ← h₂, ← smul_set_union, ← union_inter_distrib_right, union_compl_self, univ_inter]

/-- All crossing pairs through one plane have the same stabiliser. -/
theorem stabilizer_inf_eq (h : IsPlane A Z) (hD : IsPlane B D) (hE : IsPlane B' E)
    (hXD : Crosses Z D) (hXE : Crosses Z E) :
    MulAction.stabilizer G Z ⊓ MulAction.stabilizer G D =
      MulAction.stabilizer G Z ⊓ MulAction.stabilizer G E :=
  le_antisymm (fun _ hx => ⟨hx.1, h.smul_eq_of_crosses hP hD hE hXD hXE hx.1 hx.2⟩)
    fun _ hx => ⟨hx.1, h.smul_eq_of_crosses hP hE hD hXE hXD hx.1 hx.2⟩

/-- The stabiliser of a crossing pair contains an element of infinite order that every element
normalising the stabiliser carries to itself or to its inverse. -/
theorem exists_conj_eq_or_eq_inv (h : IsPlane A Z) (hD : IsPlane B D) (hX : Crosses Z D) :
    ∃ c : G, ¬ IsOfFinOrder c ∧ c ∈ MulAction.stabilizer G Z ⊓ MulAction.stabilizer G D ∧
      ∀ g, (MulAction.stabilizer G Z ⊓ MulAction.stabilizer G D).map (MulAut.conj g).toMonoidHom =
        MulAction.stabilizer G Z ⊓ MulAction.stabilizer G D →
        g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  obtain ⟨F, m, hm, hmc, hle, -, -⟩ := h.exists_frame_of_crosses hP hD hX
  set M := MulAction.stabilizer G Z ⊓ MulAction.stabilizer G D with hM
  have hAM : A ⊓ B ≤ M := inf_le_inf h.le_stabilizer hD.le_stabilizer
  have hi : (A ⊓ B).relIndex M ≠ 0 := Subgroup.relIndex_inf_ne_zero
    (fun e => h.relIndex_stabilizer_ne_zero (Subgroup.relIndex_eq_zero_of_le_right inf_le_left e))
    (fun e => hD.relIndex_stabilizer_ne_zero (Subgroup.relIndex_eq_zero_of_le_right inf_le_right e))
  set k := ((A ⊓ B).relIndex M).factorial with hk
  set K := Subgroup.closure ((fun x => x ^ k) '' (M : Set G)) with hK
  have hpow : ∀ x ∈ M, x ^ k ∈ A ⊓ B := fun x hx => by
    obtain ⟨n, hn, hnle, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi (⟨x, hx⟩ : M)
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hn hnle
    rw [hk]
    change n ≤ (A ⊓ B).relIndex M at hnle
    rw [show ((A ⊓ B).relIndex M).factorial = n * d from hd, pow_mul]
    exact Subgroup.pow_mem _ (by simpa [Subgroup.mem_subgroupOf] using hmem) d
  have hKle : K ≤ Subgroup.zpowers F.a := by
    rw [hK, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hle (hpow x hx)
  have : IsCyclic K :=
    isCyclic_of_injective (Subgroup.inclusion hKle) (Subgroup.inclusion_injective hKle)
  obtain ⟨⟨c, hcK⟩, hgen⟩ := IsCyclic.exists_generator (α := K)
  have hKc : K = Subgroup.zpowers c := le_antisymm (fun y hy => by
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨y, hy⟩)
    exact Subgroup.mem_zpowers_iff.2 ⟨l, congrArg Subtype.val hl⟩) (Subgroup.zpowers_le.2 hcK)
  have hcne : c ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot] at hKc
    have : (F.a ^ m) ^ k ∈ K := Subgroup.subset_closure ⟨_, hAM hmc, rfl⟩
    rw [hKc, Subgroup.mem_bot, ← zpow_natCast, ← zpow_mul, F.a_zpow] at this
    rcases mul_eq_zero.1 (F.elt_injective (this.trans F.elt_zero.symm)).1 with e | e
    · exact hm e
    · exact Nat.factorial_ne_zero _ (by exact_mod_cast e : k = 0)
  have hinf : ¬ IsOfFinOrder c := hP.torsion_free c hcne
  have hKM : K ≤ M := by
    rw [hK, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact M.pow_mem hx k
  refine ⟨c, hinf, hKM hcK, fun g hg => ?_⟩
  have hconj : K.map (MulAut.conj g).toMonoidHom = K := by
    rw [hK, MonoidHom.map_closure, ← image_comp]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨MulAut.conj g x, hg ▸ Subgroup.mem_map_of_mem _ hx, (map_pow (MulAut.conj g) x k).symm⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hg] at hx
      obtain ⟨x, hx', rfl⟩ := hx
      exact ⟨x, hx', map_pow (MulAut.conj g) x k⟩
  rw [hKc, MonoidHom.map_zpowers] at hconj
  change Subgroup.zpowers (g * c * g⁻¹) = _ at hconj
  have h₁ : g * c * g⁻¹ ∈ Subgroup.zpowers c := hconj ▸ Subgroup.mem_zpowers _
  have h₂ : c ∈ Subgroup.zpowers (g * c * g⁻¹) := hconj.symm ▸ Subgroup.mem_zpowers _
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h₁
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h₂
  rw [← hi, ← zpow_mul] at hj
  have : i * j = 1 := injective_zpow_iff_not_isOfFinOrder.2 hinf (hj.trans (zpow_one c).symm)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one this with rfl | rfl
  · exact Or.inl (by rw [← hi, zpow_one])
  · exact Or.inr (by rw [← hi, zpow_neg_one])

end IsPlane

end TorusTheorem
