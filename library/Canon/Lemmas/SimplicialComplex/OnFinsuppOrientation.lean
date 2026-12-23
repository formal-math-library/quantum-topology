/-
Orientations of the standard realisation of an abstract complex.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Orientations of the standard realisation of an abstract complex

* `Geometry.SimplicialComplex.Orientation.ofLists`: an orientation of the standard realisation of an
  abstract complex, given by the positive lists of the vertices of its simplices.
-/

noncomputable section

namespace Geometry.SimplicialComplex

variable {ι : Type*} [DecidableEq ι] {P : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The basis vectors of a list of vertices. -/
abbrev basisList (f : Fin (n + 1) → ι) : Fin (n + 1) → ι →₀ ℝ :=
  fun i => Finsupp.single (f i) 1

/-- A list of basis vectors lists a simplex of the realisation exactly when the list of their
indices lists a simplex of the abstract complex. -/
theorem isOrderedFace_basisList {f : Fin (n + 1) → ι} :
    (onFinsupp (𝕜 := ℝ) P).IsOrderedFace (basisList f) ↔
      Function.Injective f ∧ Finset.univ.image f ∈ P.faces := by
  refine and_congr (single_one_injective.of_comp_iff f) ?_
  rw [← image_single_mem_faces_onFinsupp P, Finset.image_image]
  rfl

/-- Every list of a simplex of the realisation consists of basis vectors. -/
theorem IsOrderedFace.exists_basisList {w : Fin (n + 1) → ι →₀ ℝ}
    (h : (onFinsupp (𝕜 := ℝ) P).IsOrderedFace w) : ∃ f : Fin (n + 1) → ι, basisList f = w := by
  obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp h.2
  have hw (i : Fin (n + 1)) : ∃ x, Finsupp.single x (1 : ℝ) = w i := by
    have : w i ∈ Finset.univ.image w := Finset.mem_image_of_mem w (Finset.mem_univ i)
    rw [← hu] at this
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
    exact ⟨x, hx⟩
  choose f hf using hw
  exact ⟨f, funext hf⟩

omit [DecidableEq ι] in
/-- The basis vectors determine the list of vertices. -/
theorem basisList_injective : Function.Injective (basisList : (Fin (n + 1) → ι) → _) :=
  fun _ _ h => funext fun i => single_one_injective (congrFun h i)

/-- The values of a map on three numbers, listed. -/
theorem image_univ_fin_three (t : Fin 3 → ι) : Finset.univ.image t = {t 0, t 1, t 2} := by
  ext
  simp [Fin.exists_fin_succ, eq_comm]

open Classical in
/-- The orientation of the standard realisation with the positive lists `Q`. -/
def Orientation.ofLists (Q : (Fin (n + 1) → ι) → Prop)
    (hperm : ∀ f : Fin (n + 1) → ι, Function.Injective f → Finset.univ.image f ∈ P.faces →
      ∀ π : Equiv.Perm (Fin (n + 1)), Q (f ∘ π) ↔ (Q f ↔ Equiv.Perm.sign π = 1))
    (hopp : ∀ f g : Fin (n + 1) → ι, Function.Injective f → Finset.univ.image f ∈ P.faces →
      Function.Injective g → Finset.univ.image g ∈ P.faces → f 0 ≠ g 0 →
      (∀ i : Fin n, f i.succ = g i.succ) → (Q f ↔ ¬ Q g)) :
    (onFinsupp (𝕜 := ℝ) P).Orientation n where
  toFun w := if h : (onFinsupp (𝕜 := ℝ) P).IsOrderedFace w then
    if Q h.exists_basisList.choose then 1 else -1 else 0
  toFun_eq_zero w hw := dif_neg hw
  toFun_eq_one_or w hw := by
    rw [dif_pos hw]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  toFun_comp_perm w π := by
    have himg : Finset.univ.image (w ∘ π) = Finset.univ.image w := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have hiff : (onFinsupp (𝕜 := ℝ) P).IsOrderedFace (w ∘ π) ↔
        (onFinsupp (𝕜 := ℝ) P).IsOrderedFace w :=
      and_congr (Equiv.injective_comp π w) (by rw [himg])
    by_cases hw : (onFinsupp (𝕜 := ℝ) P).IsOrderedFace w
    · have hw' := hiff.2 hw
      have hf := hw.exists_basisList.choose_spec
      have hf' : hw'.exists_basisList.choose = hw.exists_basisList.choose ∘ π :=
        basisList_injective (hw'.exists_basisList.choose_spec.trans (by
          rw [← congrArg (· ∘ π) hf]; rfl))
      have hl := isOrderedFace_basisList.1 (hf.symm ▸ hw)
      have := hperm _ hl.1 hl.2 π
      rw [dif_pos hw, dif_pos hw', hf']
      by_cases hQ : Q hw.exists_basisList.choose <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [this, hQ, h]
    · rw [dif_neg hw, dif_neg (mt hiff.1 hw), mul_zero]
  opposite a b g hab _ ha hb := by
    rw [dif_pos ha, dif_pos hb]
    have hf := ha.exists_basisList.choose_spec
    have hg := hb.exists_basisList.choose_spec
    have h₁ := isOrderedFace_basisList.1 (hf.symm ▸ ha)
    have h₂ := isOrderedFace_basisList.1 (hg.symm ▸ hb)
    have := hopp _ _ h₁.1 h₁.2 h₂.1 h₂.2
      (fun h => hab ((congrFun hf 0).symm.trans
        ((congrArg (fun x => Finsupp.single x (1 : ℝ)) h).trans (congrFun hg 0))))
      fun i => single_one_injective ((congrFun hf i.succ).trans (congrFun hg i.succ).symm)
    by_cases hQ : Q hb.exists_basisList.choose <;> simp [this, hQ]

/-- The sign of a list of vertices. -/
theorem Orientation.ofLists_basisList {Q : (Fin (n + 1) → ι) → Prop} {hperm hopp}
    {f : Fin (n + 1) → ι} (hf : Function.Injective f) (hfP : Finset.univ.image f ∈ P.faces) :
    (Orientation.ofLists (P := P) Q hperm hopp).toFun (basisList f) = 1 ↔ Q f := by
  have h := isOrderedFace_basisList.2 ⟨hf, hfP⟩
  have hf' : h.exists_basisList.choose = f := basisList_injective h.exists_basisList.choose_spec
  refine (Eq.congr_left (dif_pos h)).trans ?_
  rw [hf']
  split_ifs with hQ <;> simp [hQ]

end Geometry.SimplicialComplex

end
