/-
Symplectic automorphisms of the exponent vectors that fix a generator of the top handle.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.StableMappingClass.Torelli.HandleEmbedding
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Stabiliser

/-!
# The stabiliser of a generator in the standard lattice

An isometry of the standard lattice of `n + 1` handles that fixes the class `a` of the top handle
sends the class `b` to `b + k a + r` with `r` in the lower handles and acts on these by an
isometry `C`, corrected by the multiple `ω(C v, r)` of `a`; the triple `(r, k, C)` determines it
and is arbitrary.

## Main results

* `StableMappingClass.Unimodular.homAction_ext_inclVec`: the extension along handles on vectors.
* `StableMappingClass.Unimodular.exists_normalForm`, `exists_isometry_normalForm`,
  `normalForm_eq`: the normal form.
-/

open Surface.Johnson
open StableMappingClass.Handles (incl inclGen ext)

noncomputable section

namespace StableMappingClass.Unimodular

variable {g k n : ℕ}

/-- An automorphism that fixes the surface word acts by an isometry. -/
theorem homAction_mem_isometries {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hα : α ∈ wordStabilizer g) : Johnson.homAction g α ∈ isometries (form (g := g)) :=
  fun u v => Johnson.form_linMap α.toMonoidHom hα u v

/-- The inclusion of the vectors of the chosen handles. -/
def inclVec (T : Fin k ↪o Fin g) : Homology k →ₗ[ℤ] Homology g :=
  Finsupp.lmapDomain ℤ ℤ (Sum.map T T)

/-- The inclusion of a basis vector. -/
theorem inclVec_single (T : Fin k ↪o Fin g) (y : Fin k ⊕ Fin k) (m : ℤ) :
    inclVec T (Finsupp.single y m) = Finsupp.single (Sum.map T T y) m :=
  Finsupp.mapDomain_single

/-- The inclusion is injective. -/
theorem inclVec_injective (T : Fin k ↪o Fin g) : Function.Injective (inclVec T) :=
  Finsupp.mapDomain_injective (Handles.sumMap_injective T)

/-- The inclusion preserves the form. -/
theorem form_inclVec (T : Fin k ↪o Fin g) (u v : Homology k) :
    form (inclVec T u) (inclVec T v) = form u v := by
  suffices h : form.compl₁₂ (inclVec T) (inclVec T) = form from LinearMap.congr_fun₂ h u v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| Finsupp.lhom_ext' fun q =>
    LinearMap.ext_ring ?_
  show form (inclVec T (Finsupp.single p 1)) (inclVec T (Finsupp.single q 1)) =
    form (Finsupp.single p 1) (Finsupp.single q 1)
  rw [inclVec_single, inclVec_single, form_single, form_single]
  rcases p with i | i <;> rcases q with j | j <;> simp [J_entries]

/-- The exponents of the inclusion of an element. -/
theorem expo_incl (T : Fin k ↪o Fin g) (f : FreeGroup (Fin k ⊕ Fin k)) :
    expo (incl T f) = inclVec T (expo f) := by
  induction f using FreeGroup.induction_on with
  | C1 => simp
  | of x => rw [Handles.incl_of, inclGen, expo_of, inclVec_single]; simp
  | inv_of x ih => simp only [map_inv, expo_inv, ih, map_neg]
  | mul a b ha hb => simp only [map_mul, expo_mul, ha, hb, map_add]

/-- The extension along handles acts on the included vectors as the automorphism. -/
theorem homAction_ext_inclVec (T : Fin k ↪o Fin g) (α : MulAut (FreeGroup (Fin k ⊕ Fin k)))
    (v : Homology k) :
    Johnson.homAction g (ext T α) (inclVec T v) = inclVec T (Johnson.homAction k α v) := by
  suffices h : (Johnson.homAction g (ext T α)).toLinearMap ∘ₗ inclVec T =
      inclVec T ∘ₗ (Johnson.homAction k α).toLinearMap from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  show Johnson.homAction g (ext T α) (inclVec T (Finsupp.single y 1)) =
    inclVec T (Johnson.homAction k α (Finsupp.single y 1))
  rw [← expo_of, ← expo_incl, Johnson.homAction_expo, Handles.ext_incl, Johnson.homAction_expo,
    expo_incl]

/-- The extension along handles fixes the vectors of the other handles. -/
theorem homAction_ext_single (T : Fin k ↪o Fin g) (α : MulAut (FreeGroup (Fin k ⊕ Fin k)))
    {x : Fin g ⊕ Fin g} (hx : Sum.elim id id x ∉ Set.range T) (m : ℤ) :
    Johnson.homAction g (ext T α) (Finsupp.single x m) = Finsupp.single x m := by
  rw [← Finsupp.smul_single_one, map_smul, ← expo_of, Johnson.homAction_expo,
    Handles.ext_of_notMem T α hx]

/-- The lower handles of `n + 1` handles. -/
abbrev lower (n : ℕ) : Fin n ↪o Fin (n + 1) := Fin.castLEOrderEmb n.le_succ

/-- The class of the first generator of the top handle. -/
abbrev topA (n : ℕ) : Homology (n + 1) := Finsupp.single (Sum.inl (Fin.last n)) 1

/-- The class of the second generator of the top handle. -/
abbrev topB (n : ℕ) : Homology (n + 1) := Finsupp.single (Sum.inr (Fin.last n)) 1

/-- The two top classes have product `-1`. -/
theorem form_topA_topB (n : ℕ) : form (topA n) (topB n) = -1 := by
  simp [form_single, J_entries]

/-- The lower handles are orthogonal to the top one. -/
theorem form_top_inclVec (v : Homology n) :
    form (topA n) (inclVec (lower n) v) = 0 ∧ form (topB n) (inclVec (lower n) v) = 0 := by
  constructor <;>
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [map_add, map_add, hf, hf', add_zero]
    | single p m =>
      rw [inclVec_single, ← Finsupp.smul_single_one (Sum.map (lower n) (lower n) p), map_zsmul,
        form_single]
      rcases p with i | i <;>
        simp [J_entries, Fin.ext_iff, ne_of_gt i.isLt]

/-- The vectors orthogonal to the top handle are those of the lower handles. -/
theorem exists_inclVec_eq {v : Homology (n + 1)} (ha : form (topA n) v = 0)
    (hb : form (topB n) v = 0) : ∃ u, inclVec (lower n) u = v := by
  rw [(isLattice_form (n + 1)).swap v (topA n), form_single_inl, neg_eq_zero] at ha
  rw [(isLattice_form (n + 1)).swap v (topB n), form_single_inr, neg_neg] at hb
  refine ⟨v.comapDomain (Sum.map (lower n) (lower n)) (Handles.sumMap_injective _).injOn,
    Finsupp.mapDomain_comapDomain _ (Handles.sumMap_injective _) _ fun x hx => ?_⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
  rcases x with i | i <;> induction i using Fin.lastCases with
  | last => first | exact (hx hb).elim | exact (hx ha).elim
  | cast i => first | exact ⟨Sum.inl i, rfl⟩ | exact ⟨Sum.inr i, rfl⟩

/-- Two linear maps agree when they agree on the top handle and on the lower ones. -/
theorem linearMap_ext_top {M : Type*} [AddCommGroup M] {φ ψ : Homology (n + 1) →ₗ[ℤ] M}
    (ha : φ (topA n) = ψ (topA n)) (hb : φ (topB n) = ψ (topB n))
    (hl : ∀ v, φ (inclVec (lower n) v) = ψ (inclVec (lower n) v)) : φ = ψ := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rcases x with i | i <;> induction i using Fin.lastCases with
  | last => first | exact ha | exact hb
  | cast i =>
    first
    | (have := hl (Finsupp.single (Sum.inl i) 1); rw [inclVec_single] at this; exact this)
    | (have := hl (Finsupp.single (Sum.inr i) 1); rw [inclVec_single] at this; exact this)

/-- An automorphism has the normal form `(r, k, C)`. -/
structure HasNormalForm (A : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)) (r : Homology n) (m : ℤ)
    (C : Homology n ≃ₗ[ℤ] Homology n) : Prop where
  apply_topA : A (topA n) = topA n
  apply_topB : A (topB n) = topB n + m • topA n + inclVec (lower n) r
  apply_lower : ∀ v, A (inclVec (lower n) v) = inclVec (lower n) (C v) + form (C v) r • topA n

/-- The normal form determines the automorphism. -/
theorem normalForm_eq {A A' : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)} {r : Homology n} {m : ℤ}
    {C : Homology n ≃ₗ[ℤ] Homology n} (hA : HasNormalForm A r m C)
    (hA' : HasNormalForm A' r m C) : A = A' :=
  LinearEquiv.toLinearMap_injective <| linearMap_ext_top
    (hA.apply_topA.trans hA'.apply_topA.symm) (hA.apply_topB.trans hA'.apply_topB.symm)
    fun v => (hA.apply_lower v).trans (hA'.apply_lower v).symm

/-- Every isometry fixing the top first class has a normal form. -/
theorem exists_normalForm {A : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)}
    (hA : A ∈ isometries (form (g := n + 1))) (hAa : A (topA n) = topA n) :
    ∃ r m C, C ∈ isometries (form (g := n)) ∧ HasNormalForm A r m C := by
  have h := isLattice_form (n + 1)
  have hab : form (topA n) (-topB n) = 1 := by simp [form_topA_topB]
  obtain ⟨r₀, m₀, hr₀, B, hbr₀, hB, hBa, hBb, rfl⟩ := exists_heis_factor h hab hA hAa
  have hBb' : B (topB n) = topB n := by simpa using hBb
  obtain ⟨r, hr⟩ := exists_inclVec_eq (v := -r₀) (by simp [hr₀]) (by simpa using hbr₀)
  have keep : ∀ D ∈ pairStabiliser (form (g := n + 1)) (topA n) (-topB n), ∀ v,
      ∃ u, inclVec (lower n) u = D (inclVec (lower n) v) := fun D hD v => by
    have := apply_mem_complement hD (v := inclVec (lower n) v)
      (mem_complement.2 ⟨(form_top_inclVec v).1, by simp [(form_top_inclVec v).2]⟩)
    exact exists_inclVec_eq this.1 (by simpa using this.2)
  have hBm : B ∈ pairStabiliser (form (g := n + 1)) (topA n) (-topB n) := ⟨hB, hBa, hBb⟩
  choose C hC using keep B hBm
  choose C' hC' using keep B⁻¹ (inv_mem hBm)
  let e : Homology n ≃ₗ[ℤ] Homology n :=
    { toFun := C
      invFun := C'
      map_add' := fun u v => inclVec_injective (lower n) (by simp [hC])
      map_smul' := fun c v => inclVec_injective (lower n) (by simp [hC])
      left_inv := fun v => inclVec_injective (lower n) (by
        rw [hC', hC]; exact B.symm_apply_apply _)
      right_inv := fun v => inclVec_injective (lower n) (by
        rw [hC, hC']; exact B.apply_symm_apply _) }
  refine ⟨r, -m₀, e, fun u v => ?_, ?_, ?_, fun v => ?_⟩
  · rw [← form_inclVec (lower n), ← form_inclVec (lower n) u]
    show form (inclVec (lower n) (C u)) (inclVec (lower n) (C v)) = _
    rw [hC, hC, hB]
  · show heis h (topA n) r₀ m₀ hr₀ (B (topA n)) = topA n
    rw [hBa, heis_apply_self]
  · show heis h (topA n) r₀ m₀ hr₀ (B (topB n)) = _
    rw [hBb', hr]
    have hp := heis_apply_partner (k := m₀) h hab hr₀ hbr₀
    rw [map_neg, neg_eq_iff_eq_neg] at hp
    rw [hp]
    module
  · show heis h (topA n) r₀ m₀ hr₀ (B (inclVec (lower n) v)) =
      inclVec (lower n) (C v) + form (C v) r • topA n
    rw [← hC, heis_apply, (form_top_inclVec _).1, zero_smul, add_zero,
      ← form_inclVec (lower n) (C v) r, hr, map_neg, h.swap r₀ (inclVec (lower n) (C v)),
      neg_neg]

/-- Every triple is the normal form of an isometry. -/
theorem exists_isometry_normalForm (r : Homology n) (m : ℤ)
    {C : Homology n ≃ₗ[ℤ] Homology n} (hC : C ∈ isometries (form (g := n))) :
    ∃ A ∈ isometries (form (g := n + 1)), HasNormalForm A r m C := by
  have h := isLattice_form (n + 1)
  have hab : form (topA n) (-topB n) = 1 := by simp [form_topA_topB]
  obtain ⟨hr₁, hr₂⟩ := form_top_inclVec r
  have hr₀ : form (topA n) (-inclVec (lower n) r) = 0 := by simp [hr₁]
  have mem : ∀ u, inclVec (lower n) u ∈ complement (form (g := n + 1)) (topA n) (-topB n) :=
    fun u => mem_complement.2 ⟨(form_top_inclVec u).1, by simp [(form_top_inclVec u).2]⟩
  let i : Homology n ≃ₗ[ℤ] complement (form (g := n + 1)) (topA n) (-topB n) :=
    LinearEquiv.ofBijective ((inclVec (lower n)).codRestrict _ mem)
      ⟨fun u v huv => inclVec_injective _ (congrArg Subtype.val huv), fun w => by
        obtain ⟨h₁, h₂⟩ := mem_complement.1 w.2
        obtain ⟨u, hu⟩ := exists_inclVec_eq h₁ (by simpa using h₂)
        exact ⟨u, Subtype.ext hu⟩⟩
  have hi : ∀ u, (i u : Homology (n + 1)) = inclVec (lower n) u := fun _ => rfl
  have hmem : (i.symm.trans C).trans i ∈ isometries
      (LinearMap.BilinForm.restrict form
        (complement (form (g := n + 1)) (topA n) (-topB n))) := fun x y => by
    obtain ⟨u, rfl⟩ := i.surjective x
    obtain ⟨v, rfl⟩ := i.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hi, form_inclVec, hC u v]
  obtain ⟨B, ⟨hB, hBa, hBb⟩, hBext⟩ : ∃ B : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1),
      B ∈ pairStabiliser form (topA n) (-topB n) ∧
        ∀ v, B v = extendLin h hab ((i.symm.trans C).trans i).toLinearMap v :=
    ⟨_, ((pairStabiliserEquiv h hab).symm ⟨_, hmem⟩).2,
      fun v => pairStabiliserEquiv_symm_apply h hab ⟨_, hmem⟩ v⟩
  clear hmem
  refine ⟨heis h (topA n) (-inclVec (lower n) r) (-m) hr₀ * B,
    mul_mem (heis_mem_isometries h hr₀) hB, ?_, ?_, fun v => ?_⟩
  · show heis h (topA n) (-inclVec (lower n) r) (-m) hr₀ (B (topA n)) = topA n
    rw [hBa, heis_apply_self]
  · show heis h (topA n) (-inclVec (lower n) r) (-m) hr₀ (B (topB n)) = _
    rw [show B (topB n) = topB n by simpa using hBb]
    have hp := heis_apply_partner (k := -m) h hab hr₀ (by simp [hr₂])
    rw [map_neg, neg_eq_iff_eq_neg] at hp
    rw [hp]
    module
  · have hBv : B (inclVec (lower n) v) = inclVec (lower n) (C v) := by
      rw [hBext]
      obtain ⟨h₁, h₂⟩ := form_top_inclVec v
      have hv : toComplement h hab (inclVec (lower n) v) = i v := by
        rw [← hi, toComplement_coe]
      simp [extendLin_apply, hv, hi, h₁, h.swap (topB n) (inclVec (lower n) v), h₂]
    show heis h (topA n) (-inclVec (lower n) r) (-m) hr₀ (B (inclVec (lower n) v)) = _
    rw [hBv, heis_apply, (form_top_inclVec _).1, zero_smul, add_zero, ← form_inclVec (lower n),
      map_neg, LinearMap.neg_apply, h.swap (inclVec (lower n) (C v)), neg_neg]

/-- The extension from the lower handles has trivial Heisenberg part. -/
theorem normalForm_ext (α : MulAut (FreeGroup (Fin n ⊕ Fin n))) :
    HasNormalForm (Johnson.homAction (n + 1) (ext (lower n) α)) 0 0 (Johnson.homAction n α) := by
  have hlast : Fin.last n ∉ Set.range (lower n) := by
    rintro ⟨i, hi⟩
    exact absurd (congrArg Fin.val hi) (ne_of_lt i.isLt)
  refine ⟨homAction_ext_single _ _ hlast 1, ?_, fun v => ?_⟩
  · simpa using homAction_ext_single (lower n) α (x := Sum.inr (Fin.last n)) hlast 1
  · simpa using homAction_ext_inclVec (lower n) α v

end StableMappingClass.Unimodular
