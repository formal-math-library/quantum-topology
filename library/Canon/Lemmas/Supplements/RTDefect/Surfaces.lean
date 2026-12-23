/-
Punctured surfaces of all decorated spheres.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Canon.Lemmas.Supplements.RTDefect.Representatives
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CutEdge
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.WallPaths
import Canon.Lemmas.FurtherNotions.RTDefect.PieceUnique
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureSet

/-!
# Surfaces of decorated spheres

A decorated sphere `S` and points `τ` of its walls, with orientations, give a surface `R(S, τ)` with
punctures.  The tangent vectors need room: no triangle may have edges in two walls.  One cuts edges
until this is so.

## Main results

* `Supplements.exists_sphereDrawing`: the surface `R(S, τ)`.
* `Supplements.exists_sphereDrawing_of_mem`: every decorated sphere that may surround a point has
  a surface with punctures.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v

namespace Supplements

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- The corners of triangles between two walls. -/
def wallCorners (S : StratifiedComplex L 1) : Set (ℕ × ℕ × ℕ) :=
  {x | x.2.1 ≠ x.2.2 ∧ IsWallEdge S x.1 x.2.1 ∧ IsWallEdge S x.1 x.2.2 ∧
    {x.1, x.2.1, x.2.2} ∈ S.faces}

theorem finite_wallCorners (S : StratifiedComplex L 1) : (wallCorners S).Finite :=
  (S.finite_vertices.prod (S.finite_vertices.prod S.finite_vertices)).subset fun x hx =>
    ⟨mem_vertices_of_mem hx.2.2.2 (by simp), mem_vertices_of_mem hx.2.2.2 (by simp),
      mem_vertices_of_mem hx.2.2.2 (by simp)⟩

/-- If the side opposite to a corner between two walls is cut, there are fewer such corners. -/
theorem ncard_wallCorners_starEdge_lt {p a b w : ℕ} (hpa : IsWallEdge S p a)
    (hpb : IsWallEdge S p b) (hab : a ≠ b) (hf : {p, a, b} ∈ S.faces) (hw : w ∉ S.vertices) :
    (wallCorners (S.starEdge a b w)).ncard < (wallCorners S).ncard := by
  have he : {a, b} ∈ S.faces := S.isSome_of_subset hf (by simp) (by simp)
  have haw : a ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hf (by simp))
  have hbw : b ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hf (by simp))
  have hp : (p, a, b) ∈ wallCorners S := ⟨hab, hpa, hpb, hf⟩
  let r (x y : ℕ) : ℕ := if y = w then (if x = a then b else a) else y
  -- the edges in walls
  have hr {x y : ℕ} (h : IsWallEdge (S.starEdge a b w) x y) (hx : x ≠ w) :
      IsWallEdge S x (r x y) ∧ (y = w → x = a ∨ x = b) := by
    by_cases hy : y = w
    · subst hy
      obtain ⟨h₁, c, hc⟩ := (isWallEdge_starEdge_iff hab he hw).1 h.symm
      refine ⟨?_, fun _ => h₁⟩
      simp only [r, if_true]
      rcases h₁ with rfl | rfl
      · exact if_pos rfl ▸ ⟨hab, c, hc⟩
      · exact if_neg hab.symm ▸ ⟨hab.symm, c, Finset.pair_comm a x ▸ hc⟩
    · obtain ⟨h₁, c, hc⟩ := h
      refine ⟨?_, fun h => absurd h hy⟩
      simp only [r, if_neg hy]
      rw [label_starEdge, starLabel] at hc
      split_ifs at hc
      exact ⟨h₁, c, by rwa [starParent_of_notMem (by simp [hx.symm, Ne.symm hy])] at hc⟩
  have hn {x y z : ℕ} (h : {x, y, z} ∈ (S.starEdge a b w).faces) :
      ¬((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)) := fun h' =>
    (mem_faces_starEdge.1 h).1 (by simpa [Finset.insert_subset_iff] using h')
  have key {x y z : ℕ} (h : (x, y, z) ∈ wallCorners (S.starEdge a b w)) : x ≠ w := by
    rintro rfl
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    have h₁ := ((isWallEdge_starEdge_iff hab he hw).1 h₁).1
    have h₂ := ((isWallEdge_starEdge_iff hab he hw).1 h₂).1
    have h₃ := hn h₃
    simp only at h₀ h₁ h₂ h₃
    grind
  refine lt_of_le_of_lt (b := (wallCorners S \ {(p, a, b)}).ncard) ?_
    (Set.ncard_sdiff_singleton_lt_of_mem hp (finite_wallCorners S))
  refine Set.ncard_le_ncard_of_injOn (fun x => (x.1, r x.1 x.2.1, r x.1 x.2.2)) ?_ ?_
    ((finite_wallCorners S).subset Set.sdiff_subset)
  · rintro ⟨x, y, z⟩ h
    have hx := key h
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    have h₄ := (mem_faces_starEdge.1 h₃).2
    have h₅ := hn h₃
    simp only at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
    obtain ⟨h₆, h₇⟩ := hr h₁ hx
    obtain ⟨h₈, h₉⟩ := hr h₂ hx
    have h₁₀ : r x y ≠ r x z := by
      simp only [r]
      grind
    have h₁₁ : {x, r x y, r x z} ∈ S.faces := by
      convert h₄ using 1
      ext v
      by_cases h : w ∈ ({x, y, z} : Finset ℕ)
      · rw [starParent, if_pos h]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase,
          r] at h ⊢
        grind
      · rw [starParent_of_notMem h]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        simp only [r, if_neg (Ne.symm h.2.1), if_neg (Ne.symm h.2.2)]
    refine ⟨⟨h₁₀, h₆, h₈, h₁₁⟩, fun h => ?_⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, r] at h
    have := hpa.1
    have := hpb.1
    grind
  · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' e
    have hx := key h
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    obtain ⟨h₀', h₁', h₂', h₃'⟩ := h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e₁, e₂⟩ := e
    have h₇ := (hr h₁ hx).2
    have h₉ := (hr h₂ hx).2
    have h₇' := (hr h₁' hx).2
    have h₉' := (hr h₂' hx).2
    have h₅ := hn h₃
    have h₅' := hn h₃'
    simp only [r] at e₁ e₂
    simp only at h₅ h₅' h₇ h₉ h₇' h₉'
    simp only [Prod.mk.injEq, true_and]
    grind

/-- Edges can be cut until no triangle has edges in two walls. -/
theorem exists_wallCorners_eq_empty (hK : IsRealisable S) :
    ∃ R : StratifiedComplex L 1, Equivalent R S ∧ IsRealisable R ∧ wallCorners R = ∅ := by
  induction h : (wallCorners S).ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst h
    rcases (wallCorners S).eq_empty_or_nonempty with h | ⟨⟨p, a, b⟩, hab, hpa, hpb, hf⟩
    · exact ⟨S, equivalence_equivalent.refl S, hK, h⟩
    simp only at hab hpa hpb hf
    obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
    have he : {a, b} ∈ S.faces := S.isSome_of_subset hf (by simp) (by simp)
    obtain ⟨R, h₁, h₂⟩ := ih _ (ncard_wallCorners_starEdge_lt hpa hpb hab hf hw)
      (hK.starEdge hab hw he) rfl
    exact ⟨R, equivalence_equivalent.trans h₁ (equivalence_equivalent.symm
      ⟨isoStarEdge hab hw he⟩), h₂⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The surface `R(S, τ)` of a decorated sphere `S` that triangulates a smooth surface.  The points
`τ` of its walls have orientations, and every wall has a puncture. -/
theorem exists_sphereDrawing {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : @IsDefectSphere _ _ (higherAdjacency P E) 0 S) (hK : IsRealisable S)
    (hr : wallCorners S = ∅) {τ : Set (ℕ × ℤˣ)} (hτ : ∀ q ∈ τ, ∃ w, S.label {q.1} = some ⟨2, w⟩)
    (hn : ∀ p, (p, 1) ∈ τ → (p, -1) ∉ τ)
    (hw : ∀ u w, IsWallEdge S u w → ∃ p, Relation.ReflTransGen (IsWallEdge S) u p ∧
      ((∃ x, S.label {p} = some ⟨1, x⟩) ∨ ∃ ε, (p, ε) ∈ τ)) :
    ∃ d : SphereDrawing P E, d.sphere = S ∧ ∀ b p, p ∈ d.marks b ↔
      (∃ x, S.label {p} = some ⟨1, x⟩) ∧ S.orient {p} = (if b then 1 else -1) ∨
        (p, if b then 1 else -1) ∈ τ := by
  classical
  let ε (b : Bool) : ℤˣ := if b then 1 else -1
  have hε (o : ℤˣ) : ε (decide (o = 1)) = o := by
    rcases Int.units_eq_one_or o with rfl | rfl <;> rfl
  let q (b : Bool) (p : ℕ) : Prop :=
    (∃ x, S.label {p} = some ⟨1, x⟩) ∧ S.orient {p} = ε b ∨ (p, ε b) ∈ τ
  have hq {b : Bool} {p : ℕ} (h : q b p) : p ∈ S.vertices := by
    obtain ⟨⟨x, hx⟩, -⟩ | h := h
    · exact mem_faces.2 (by rw [hx]; rfl)
    · obtain ⟨x, hx⟩ := hτ _ h
      exact mem_faces.2 (by rw [hx]; rfl)
  let marks (b : Bool) : List ℕ := (S.vertexFinset.filter (q b)).toList
  have hm (b : Bool) (p : ℕ) : p ∈ marks b ↔ q b p := by
    simp only [marks, Finset.mem_toList, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => S.finite_vertices.mem_toFinset.2 (hq h)
  have hd : (marks false ++ marks true).Nodup := by
    refine List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    rintro p h₁ _ h₂ rfl
    obtain ⟨⟨x, h₁⟩, h₃⟩ | h₁ := (hm _ _).1 h₁ <;> obtain ⟨⟨y, h₂⟩, h₄⟩ | h₂ := (hm _ _).1 h₂
    · exact absurd (h₃.symm.trans h₄) (by decide)
    · obtain ⟨y, hy⟩ := hτ _ h₂
      exact absurd (h₁.symm.trans hy) (by simp)
    · obtain ⟨x, hx⟩ := hτ _ h₁
      exact absurd (h₂.symm.trans hx) (by simp)
    · exact hn p h₂ h₁
  let g (i : ι) : Option (Σ i, HigherLabel P E i) := some ⟨3, i⟩
  have hg : Function.Injective g := fun i j h =>
    eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2
  let I : Finset ι := ((S.finite_faces.image S.label).preimage hg.injOn).toFinset
  have hI (i : ι) : i ∈ I ↔ ∃ s, S.label s = some ⟨3, i⟩ := by
    refine (Set.Finite.mem_toFinset _).trans ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, ?_, h⟩⟩
    exact mem_faces.2 (by rw [h]; rfl)
  have key (b : Bool) (i : Fin (marks b).length) :
      ∃ (X : StrandLabel P E I) (v : ℕ) (ends : List ℕ),
        IsPuncture S {q | q.1 ∈ marks (decide (q.2 = 1))} (marks b)[i] X v (ε b) ends := by
    refine (exists_isPuncture_iff hS (fun r s h => (hI r).2 ⟨s, h⟩) _ (fun u w huw hu hw hf => ?_)
      _).2 ?_
    · exact Set.eq_empty_iff_forall_notMem.1 hr (_, u, w) ⟨huw, hu, hw, hf⟩
    · refine ((hm b _).1 (List.getElem_mem i.2)).imp_right fun h => ⟨hτ _ h, ?_⟩
      have hb : decide (ε b = 1) = b := by cases b <;> rfl
      rw [Set.mem_ofPred_eq, hb]
      exact List.getElem_mem i.2
  choose X v ends h using key
  refine ⟨{ sphere := S
            mem_defectSpheres := ⟨S, rfl, hS⟩
            regions := I
            mem_regions := hI
            marks := marks
            nodup_marks := hd
            mem_marks := fun p x hx => (hm _ _).2 (.inl ⟨⟨x, hx⟩, (hε _).symm⟩)
            exists_mark := fun u w huw => ?_
            strand := X
            tangent := v
            around := ends
            isPuncture := h
            surface := hK.punctured hd (fun b i => (X b i).obj) v
            isPunctured := hK.isPunctured_punctured .. }, rfl, fun b p => hm b p⟩
  obtain ⟨p, hp, hx | ⟨o, ho⟩⟩ := hw u w huw
  · exact ⟨p, _, (hm _ _).2 (.inl ⟨hx, (hε _).symm⟩), hp⟩
  · exact ⟨p, _, (hm _ _).2 (.inr ((hε o).symm ▸ ho)), hp⟩

/-- Every decorated sphere that may surround a point has a surface with punctures. -/
theorem exists_sphereDrawing_of_mem {c : Class (HigherLabel P E) 1} (hc : c ∈ defectSpheres P E) :
    ∃ d : SphereDrawing P E, Class.mk d.sphere = c := by
  obtain ⟨S, rfl, hS⟩ := hc
  obtain ⟨T, hT, hK⟩ := exists_equivalent_isRealisable (D := higherData P E) hS
  obtain ⟨R, hR, hK, hr⟩ := exists_wallCorners_eq_empty hK
  have hRS := equivalence_equivalent.trans hR hT
  have hS := FurtherNotions.DefectData.isDefectSphere_of_equivalent (D := higherData P E)
    (equivalence_equivalent.symm hRS) hS
  obtain ⟨d, hd, -⟩ := exists_sphereDrawing (P := P) (E := E) hS hK hr
    (τ := {q | (∃ w, R.label {q.1} = some ⟨2, w⟩) ∧ q.2 = 1}) (fun q h => h.1)
    (fun p _ h => absurd (show (-1 : ℤˣ) = 1 from h.2) (by decide)) fun u w h => ⟨u, .refl,
      (label_of_isWallEdge hS.1 h).symm.imp_right fun h => ⟨1, h, rfl⟩⟩
  exact ⟨d, hd ▸ class_mk_eq_mk_iff.2 hRS⟩

end Supplements

end
