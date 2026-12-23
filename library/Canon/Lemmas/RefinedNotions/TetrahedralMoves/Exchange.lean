/-
Exchanging the tetrahedra of a bipyramid.
-/
import Canon.Lemmas.RefinedNotions.TetrahedralMoves.StarShaped
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.TuraevViro.IdealTriangulation.Coordinates
import Mathlib.Topology.LocallyFinite

/-!
# Exchanging the tetrahedra of a bipyramid

Some tetrahedra of a triangulation by glued tetrahedra fill a bipyramid if they are, with the
gluings between them, the joins of a face `A` of a simplex with five vertices with all faces of the
boundary of the opposite face.  If those of another triangulation fill it from the opposite face,
and the two triangulations do not differ elsewhere, the triangulated spaces are homeomorphic.

## Main definitions

* `RefinedNotions.TetrahedralMoves.IsFilling`: the tetrahedra that fill a bipyramid.
* `RefinedNotions.TetrahedralMoves.Corresponds`: the same side in two triangulations.

## Main results

* `IsFilling.exists_map`, `IsFilling.leftInverse`: continuous maps between the triangulated spaces,
  one for each direction, which are inverse to each other.
-/

open Set Equiv ComparisonTheorems.IdealTriangulation

noncomputable section

namespace RefinedNotions.TetrahedralMoves

open TuraevViro GluedTetrahedra

section Space

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A point of a side has the same coordinates at the glued vertices of the neighbouring
tetrahedron. -/
theorem hasCoordinates_neighbour {t : T.Tet} {a : Fin 4} {x : Fin 4 → ℝ} {p : M}
    (h : HasCoordinates T t x p) (hx : x a = 0) :
    HasCoordinates T (T.neighbourSide t a).1 (x ∘ (T.gluingPerm t a).symm) p := by
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, rfl⟩ := h
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [hf]
  cases b
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    have hm : x ∘ (T.perm f).symm ∈ truncatedTetrahedron (T.ideal (T.side (f, true)).1) := by
      refine ⟨⟨fun b => h0 _, ((T.perm f).symm.sum_comp x).trans h1⟩, fun b hb => ?_⟩
      by_cases h : (T.perm f).symm b = (T.side (f, false)).2
      · rw [Function.comp_apply, h, hx]
        norm_num
      · exact h2 _ ((T.ideal_perm f _ h).1 (by rwa [apply_symm_apply]))
    exact ⟨hm, congrArg T.homeo (Quot.sound ⟨f, rfl, hx, rfl, rfl⟩).symm⟩
  · rw [neighbourSide_side_true, gluingPerm_side_true, symm_symm]
    have hx' : (x ∘ T.perm f) (T.side (f, false)).2 = 0 := by
      rw [Function.comp_apply, T.perm_apex, hx]
    have hm : x ∘ T.perm f ∈ truncatedTetrahedron (T.ideal (T.side (f, false)).1) := by
      refine ⟨⟨fun b => h0 _, (Equiv.sum_comp (T.perm f) x).trans h1⟩, fun b hb => ?_⟩
      by_cases h : b = (T.side (f, false)).2
      · rw [h, hx']
        norm_num
      · exact h2 _ ((T.ideal_perm f _ h).2 hb)
    exact ⟨hm, congrArg T.homeo (Quot.sound ⟨f, rfl, hx', rfl, by ext; simp⟩)⟩

/-- A family of continuous maps of the tetrahedra that agree on glued sides is one continuous map.
-/
theorem exists_continuous {Z : Type*} [TopologicalSpace Z]
    (F : ∀ t : T.Tet, truncatedTetrahedron (T.ideal t) → Z) (hc : ∀ t, Continuous (F t))
    (hg : ∀ t a (x : truncatedTetrahedron (T.ideal t))
      (y : truncatedTetrahedron (T.ideal (T.neighbourSide t a).1)), x.1 a = 0 →
        y.1 = x.1 ∘ (T.gluingPerm t a).symm → F t x = F (T.neighbourSide t a).1 y) :
    ∃ f : M → Z, Continuous f ∧ ∀ t x p (h : HasCoordinates T t x p), f p = F t ⟨x, h.1⟩ := by
  have key (p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t))
      (h : GlueStep T.side T.perm T.ideal p q) : F p.1 p.2 = F q.1 q.2 := by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    subst h1
    have h5 := T.neighbourSide_side_false f
    have := hg (T.side (f, false)).1 (T.side (f, false)).2 x
    rw [h5, T.gluingPerm_side_false] at this
    subst h3
    exact this y h2 h4
  refine ⟨fun p => Quot.lift (fun p => F p.1 p.2) key (T.homeo.symm p), ?_, ?_⟩
  · exact (continuous_quot_lift key (continuous_sigma hc)).comp T.homeo.symm.continuous
  · rintro t x _ ⟨hx, rfl⟩
    exact congrArg (Quot.lift _ key) (T.homeo.symm_apply_apply _)

end Space

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The tetrahedra `tet i` are the joins of the face `A` of a simplex with five vertices, `I` of
them ideal, to all but one of the other vertices: `tet i` misses the vertex `miss i` and its vertex
`a` is `lab i a`. -/
structure IsFilling (T : GluedTetrahedra M) (I : Fin 5 → Prop) (A : Finset (Fin 5)) {ι : Type}
    (tet : ι → T.Tet) (miss : ι → Fin 5) (lab : ι → Fin 4 → Fin 5) : Prop where
  tet_injective : Function.Injective tet
  miss_injective : Function.Injective miss
  miss_notMem : ∀ i, miss i ∉ A
  exists_miss : ∀ v ∉ A, ∃ i, miss i = v
  lab_injective : ∀ i, Function.Injective (lab i)
  lab_ne : ∀ i a, lab i a ≠ miss i
  ideal_iff : ∀ i a, T.ideal (tet i) a ↔ I (lab i a)
  glue : ∀ i j a, lab i a = miss j → (T.neighbourSide (tet i) a).1 = tet j ∧
    ∀ v, v ≠ a → lab j (T.gluingPerm (tet i) a v) = lab i v

namespace IsFilling

variable {I : Fin 5 → Prop} {A : Finset (Fin 5)} {ι : Type} {tet : ι → T.Tet} {miss : ι → Fin 5}
  {lab : ι → Fin 4 → Fin 5} (F : IsFilling T I A tet miss lab)
include F

/-- Every other vertex is a vertex of the tetrahedron. -/
theorem exists_lab {i : ι} {v : Fin 5} (h : v ≠ miss i) : ∃ a, lab i a = v := by
  have : Finset.univ.image (lab i) = Finset.univ.erase (miss i) :=
    Finset.eq_of_subset_of_card_le (fun w hw => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_erase.2 ⟨F.lab_ne i a, Finset.mem_univ _⟩)
      (by simp [Finset.card_image_of_injective _ (F.lab_injective i)])
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (this.symm ▸ Finset.mem_erase.2 ⟨h, Finset.mem_univ v⟩)
  exact ⟨a, ha⟩

/-- The coordinates on both sides of an inner side of the bipyramid. -/
theorem comp_lab_eq {x : Fin 5 → ℝ} {i j : ι} {a : Fin 4} (ha : lab i a = miss j)
    (hi : x (miss i) = 0) (hj : x (miss j) = 0) :
    (x ∘ lab i) ∘ (T.gluingPerm (tet i) a).symm = x ∘ lab j := by
  obtain ⟨-, h⟩ := F.glue i j a ha
  ext b
  obtain ⟨v, rfl⟩ := (T.gluingPerm (tet i) a).surjective b
  rw [Function.comp_apply, Function.comp_apply, symm_apply_apply, Function.comp_apply]
  rcases eq_or_ne v a with rfl | hv
  · obtain ⟨b, hb⟩ := F.exists_lab (ha ▸ (F.lab_ne i v).symm : miss i ≠ miss j)
    obtain ⟨w, rfl⟩ := (T.gluingPerm (tet i) v).surjective b
    obtain rfl : w = v := by_contra fun hw => F.lab_ne i w ((h w hw).symm.trans hb)
    rw [hb, hi, ha, hj]
  · rw [h v hv]

/-- A point of the bipyramid has the same position in each tetrahedron that contains it. -/
theorem hasCoordinates_of_eq_zero {x : Fin 5 → ℝ} {p : M} {i j : ι} (hi : x (miss i) = 0)
    (hj : x (miss j) = 0) (h : HasCoordinates T (tet i) (x ∘ lab i) p) :
    HasCoordinates T (tet j) (x ∘ lab j) p := by
  rcases eq_or_ne (miss j) (miss i) with hij | hij
  · rwa [F.miss_injective hij]
  · obtain ⟨a, ha⟩ := F.exists_lab hij
    have := hasCoordinates_neighbour T h (a := a) (by rw [Function.comp_apply, ha, hj])
    rwa [(F.glue i j a ha).1, F.comp_lab_eq ha hi hj] at this

theorem sum_eq (i : ι) (x : Fin 5 → ℝ) : ∑ v, x v = x (miss i) + ∑ a, x (lab i a) := by
  have : Finset.univ.image (lab i) = Finset.univ.erase (miss i) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ F.lab_ne i a, F.exists_lab⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (miss i)), ← this,
    Finset.sum_image (F.lab_injective i).injOn]

/-- The coordinates of a point of the body in a tetrahedron that contains it. -/
theorem comp_lab_mem {x : Fin 5 → ℝ} (hx : x ∈ body I A) {i : ι} (hi : x (miss i) = 0) :
    x ∘ lab i ∈ truncatedTetrahedron (T.ideal (tet i)) :=
  ⟨⟨fun _ => hx.1 _, by rw [← hx.2.1, F.sum_eq i, hi, zero_add]; rfl⟩,
    fun a ha => hx.2.2.2 _ ((F.ideal_iff i a).1 ha)⟩

/-- The points of the bipyramid form one continuous map of the body to the triangulated space. -/
theorem exists_position : ∃ f : body I A → M, Continuous f ∧
    ∀ x i, x.1 (miss i) = 0 → HasCoordinates T (tet i) (x.1 ∘ lab i) (f x) := by
  have hex (x : body I A) : ∃ p, ∀ i, x.1 (miss i) = 0 →
      HasCoordinates T (tet i) (x.1 ∘ lab i) p := by
    obtain ⟨v, hv, hxv⟩ := x.2.2.2.1
    obtain ⟨i, rfl⟩ := F.exists_miss v hv
    exact ⟨_, fun j hj => F.hasCoordinates_of_eq_zero hxv hj ⟨F.comp_lab_mem x.2 hxv, rfl⟩⟩
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  have : Finite ι := .of_injective _ F.miss_injective
  refine (locallyFinite_of_finite fun i => {x : body I A | x.1 (miss i) = 0}).continuous ?_
    (fun i => isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
    fun i => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨v, hv, hxv⟩ := x.2.2.2.1
    obtain ⟨i, rfl⟩ := F.exists_miss v hv
    exact mem_iUnion.2 ⟨i, hxv⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h0 : Continuous fun x : {x : body I A | x.1 (miss i) = 0} => x.1.1 ∘ lab i :=
      continuous_pi fun a => (continuous_apply (lab i a)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have h : Continuous fun x : {x : body I A | x.1 (miss i) = 0} =>
        T.homeo (Quot.mk _ ⟨tet i, x.1.1 ∘ lab i, F.comp_lab_mem x.1.2 x.2⟩) :=
      T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        (h0.subtype_mk _)))
    convert h using 1
    ext x
    exact (hf x.1 i x.2).2.symm

end IsFilling

/-- The point of the bipyramid with the coordinates `x` in a tetrahedron with the vertices `l`. -/
def spread (l : Fin 4 → Fin 5) (x : Fin 4 → ℝ) (v : Fin 5) : ℝ :=
  ∑ a, if l a = v then x a else 0

theorem continuous_spread (l : Fin 4 → Fin 5) : Continuous (spread l) := by
  refine continuous_pi fun v => continuous_finsetSum _ fun a _ => ?_
  split_ifs <;> fun_prop

theorem spread_apply {l : Fin 4 → Fin 5} (hl : Function.Injective l) (x : Fin 4 → ℝ) (a : Fin 4) :
    spread l x (l a) = x a := by
  simp [spread, hl.eq_iff]

theorem spread_of_forall_ne {l : Fin 4 → Fin 5} {v : Fin 5} (h : ∀ a, l a ≠ v) (x : Fin 4 → ℝ) :
    spread l x v = 0 := by
  simp [spread, h]

/-- The side `x` of the one triangulation is the side `x'` of the other, with the vertices renamed
by `φ`: both are the same side of a common tetrahedron or of the bipyramid. -/
def Corresponds {ι κ : Type} {tet : ι → T.Tet} (miss : ι → Fin 5) (lab : ι → Fin 4 → Fin 5)
    (tet' : κ → T'.Tet) (miss' : κ → Fin 5) (lab' : κ → Fin 4 → Fin 5)
    (keep : {t : T.Tet // t ∉ range tet} → T'.Tet) (x : T.Tet × Fin 4) (x' : T'.Tet × Fin 4)
    (φ : Perm (Fin 4)) : Prop :=
  (∃ h, x' = (keep ⟨x.1, h⟩, x.2) ∧ φ = 1) ∨
    ∃ i k, x.1 = tet i ∧ lab i x.2 = miss' k ∧ x'.1 = tet' k ∧ lab' k x'.2 = miss i ∧
      φ x.2 = x'.2 ∧ ∀ v, v ≠ x.2 → lab' k (φ v) = lab i v

namespace IsFilling

variable {I : Fin 5 → Prop} {A B : Finset (Fin 5)} {ι κ : Type} {tet : ι → T.Tet}
  {miss : ι → Fin 5} {lab : ι → Fin 4 → Fin 5} (F : IsFilling T I A tet miss lab)
  {tet' : κ → T'.Tet} {miss' : κ → Fin 5} {lab' : κ → Fin 4 → Fin 5}
  (F' : IsFilling T' I B tet' miss' lab')
include F

theorem spread_miss (i : ι) (x : Fin 4 → ℝ) : spread (lab i) x (miss i) = 0 :=
  spread_of_forall_ne (F.lab_ne i) x

theorem spread_comp_lab {i : ι} {x : Fin 5 → ℝ} (hi : x (miss i) = 0) :
    spread (lab i) (x ∘ lab i) = x := by
  ext v
  rcases eq_or_ne v (miss i) with rfl | hv
  · rw [F.spread_miss, hi]
  · obtain ⟨a, rfl⟩ := F.exists_lab hv
    exact spread_apply (F.lab_injective i) _ a

theorem spread_mem {i : ι} {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron (T.ideal (tet i))) :
    spread (lab i) x ∈ body I A := by
  have h (v : Fin 5) (hv : v ≠ miss i) : ∃ a, lab i a = v ∧ spread (lab i) x v = x a := by
    obtain ⟨a, rfl⟩ := F.exists_lab hv
    exact ⟨a, rfl, spread_apply (F.lab_injective i) x a⟩
  refine ⟨fun v => ?_, ?_, ⟨miss i, F.miss_notMem i, F.spread_miss i x⟩, fun v hI => ?_⟩
  · refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    exacts [hx.1.1 a, le_rfl]
  · rw [F.sum_eq i, F.spread_miss, zero_add, ← hx.1.2]
    exact Finset.sum_congr rfl fun a _ => spread_apply (F.lab_injective i) x a
  · rcases eq_or_ne v (miss i) with rfl | hv
    · rw [F.spread_miss]
      norm_num
    · obtain ⟨a, rfl, ha⟩ := h v hv
      exact ha.trans_le (hx.2 a ((F.ideal_iff i a).2 hI))

include F' in
open Classical in
/-- The change of the tetrahedra of the bipyramid as a map of the triangulated spaces. -/
theorem exists_map (hAB : ∀ v, v ∈ B ↔ v ∉ A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hA' : 2 ≤ A.card) (hB' : 2 ≤ B.card) {keep : {t : T.Tet // t ∉ range tet} → T'.Tet}
    (hkeep : ∀ t a, T'.ideal (keep t) a ↔ T.ideal t.1 a)
    (outer : ∀ x : T.Tet × Fin 4, (∃ i j, x.1 = tet i ∧ lab i x.2 = miss j) ∨
      ∃ x' φ ψ, Corresponds miss lab tet' miss' lab' keep x x' φ ∧
        Corresponds miss lab tet' miss' lab' keep (T.neighbourSide x.1 x.2)
          (T'.neighbourSide x'.1 x'.2) ψ ∧
        T'.gluingPerm x'.1 x'.2 = ψ * T.gluingPerm x.1 x.2 * φ⁻¹) :
    ∃ f : M → M', Continuous f ∧
      (∀ t x p, HasCoordinates T t.1 x p → HasCoordinates T' (keep t) x (f p)) ∧
      ∀ i k x p, x ∈ body I A → x (miss i) = 0 → exchange I A B hA x (miss' k) = 0 →
        HasCoordinates T (tet i) (x ∘ lab i) p →
          HasCoordinates T' (tet' k) (exchange I A B hA x ∘ lab' k) (f p) := by
  obtain ⟨g, hg, hgp'⟩ := F'.exists_position
  have hgp {x : Fin 5 → ℝ} (hx : x ∈ body I B) {k : κ} (hk : x (miss' k) = 0) :
      HasCoordinates T' (tet' k) (x ∘ lab' k) (g ⟨x, hx⟩) := hgp' ⟨x, hx⟩ k hk
  have hex {x : Fin 5 → ℝ} (hx : x ∈ body I A) := (toRay_exchange hAB hA hB hA' hB' hx).1
  have hcut {t : T.Tet} (h : t ∉ range tet) {x : Fin 4 → ℝ}
      (hx : x ∈ truncatedTetrahedron (T.ideal t)) :
      x ∈ truncatedTetrahedron (T'.ideal (keep ⟨t, h⟩)) :=
    ⟨hx.1, fun a ha => hx.2 a ((hkeep _ a).1 ha)⟩
  have hmem {t : T.Tet} (h : t ∈ range tet) {x : Fin 4 → ℝ}
      (hx : x ∈ truncatedTetrahedron (T.ideal t)) : spread (lab h.choose) x ∈ body I A :=
    F.spread_mem (by rwa [h.choose_spec])
  let G (t : T.Tet) (x : truncatedTetrahedron (T.ideal t)) : M' :=
    if h : t ∈ range tet then g ⟨_, hex (hmem h x.2)⟩
    else T'.homeo (Quot.mk _ ⟨keep ⟨t, h⟩, x.1, hcut h x.2⟩)
  have hG (i : ι) (x : truncatedTetrahedron (T.ideal (tet i))) :
      G (tet i) x = g ⟨_, hex (F.spread_mem x.2)⟩ := by
    have h : tet i ∈ range tet := ⟨i, rfl⟩
    have : h.choose = i := F.tet_injective h.choose_spec
    simp only [G, dif_pos h, this]
  have hcorr {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
      (h : Corresponds miss lab tet' miss' lab' keep x x' φ)
      (y : truncatedTetrahedron (T.ideal x.1)) (hy : y.1 x.2 = 0) :
      φ x.2 = x'.2 ∧ HasCoordinates T' x'.1 (y.1 ∘ φ.symm) (G x.1 y) := by
    obtain ⟨t, a⟩ := x
    obtain ⟨ht, rfl, rfl⟩ | ⟨i, k, hi, h1, h2, h3, h4, h5⟩ := h
    · simp only [G, dif_neg ht]
      exact ⟨rfl, hcut ht y.2, rfl⟩
    · dsimp only at hi h1 h4 h5 hy
      subst hi
      rw [hG, h2]
      have hz : spread (lab i) y.1 (miss' k) = 0 := by
        rw [← h1, spread_apply (F.lab_injective i), hy]
      have he : exchange I A B hA (spread (lab i) y.1) = spread (lab i) y.1 :=
        exchange_eq_self hA (F.spread_mem y.2)
          (by_contra fun h => F'.miss_notMem k ((hAB _).2 h)) hz
      refine ⟨h4, ?_⟩
      convert hgp (hex (F.spread_mem y.2)) (k := k) (by rw [he, hz]) using 1
      ext b
      obtain ⟨v, rfl⟩ := φ.surjective b
      rw [he, Function.comp_apply, Function.comp_apply, symm_apply_apply]
      rcases eq_or_ne v a with rfl | hv
      · rw [h4, h3, F.spread_miss, hy]
      · rw [h5 v hv, spread_apply (F.lab_injective i)]
  have hglue (t : T.Tet) (a : Fin 4) (x : truncatedTetrahedron (T.ideal t))
      (y : truncatedTetrahedron (T.ideal (T.neighbourSide t a).1)) (hx : x.1 a = 0)
      (hy : y.1 = x.1 ∘ (T.gluingPerm t a).symm) : G t x = G (T.neighbourSide t a).1 y := by
    obtain ⟨i, j, hi, hl⟩ | ⟨x', φ, ψ, h1, h2, h3⟩ := outer (t, a)
    · dsimp only at hi hl
      subst hi
      obtain ⟨hn, hp⟩ := F.glue i j a hl
      revert y
      generalize (T.neighbourSide (tet i) a).1 = t' at hn
      subst hn
      intro y hy
      rw [hG, hG]
      suffices h : spread (lab i) x.1 = spread (lab j) y.1 by simp only [h]
      have h0 : spread (lab i) x.1 (miss j) = 0 := by
        rw [← hl, spread_apply (F.lab_injective i), hx]
      have h1 : spread (lab i) x.1 ∘ lab i = x.1 := funext (spread_apply (F.lab_injective i) _)
      rw [hy, ← F.spread_comp_lab h0, ← F.comp_lab_eq hl (F.spread_miss i _) h0, h1]
    · obtain ⟨e0, e1⟩ := hcorr h1 x hx
      have e2 := hasCoordinates_neighbour T' e1 (a := x'.2) (by
        rw [← e0, Function.comp_apply, symm_apply_apply, hx])
      obtain ⟨-, e3⟩ := hcorr h2 y (by
        rw [hy, Function.comp_apply, ← T.gluingPerm_apply_self, symm_apply_apply, hx])
      have : (x.1 ∘ φ.symm) ∘ (T'.gluingPerm x'.1 x'.2).symm = y.1 ∘ ψ.symm := by
        ext b
        obtain ⟨v, rfl⟩ := (T'.gluingPerm x'.1 x'.2).surjective b
        rw [Function.comp_apply, symm_apply_apply, h3, hy]
        simp [Perm.mul_apply, Perm.inv_def]
      rw [this] at e2
      exact e2.2.symm.trans e3.2
  have hc (t : T.Tet) : Continuous (G t) := by
    by_cases h : t ∈ range tet
    · obtain ⟨i, rfl⟩ := h
      rw [show G (tet i) = fun x => g ⟨_, hex (F.spread_mem x.2)⟩ from funext (hG i)]
      exact hg.comp (((continuousOn_exchange hA hA' hB').comp_continuous
        ((continuous_spread (lab i)).comp continuous_subtype_val)
        fun x => F.spread_mem x.2).subtype_mk _)
    · simp only [G, dif_neg h]
      exact T'.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        (continuous_subtype_val.subtype_mk _)))
  obtain ⟨f, hf, hfG⟩ := exists_continuous T G hc hglue
  refine ⟨f, hf, fun t x p h => ?_, fun i k x p hx hi hk h => ?_⟩
  · rw [hfG _ _ _ h]
    simp only [G, dif_neg t.2]
    exact ⟨hcut t.2 h.1, rfl⟩
  · rw [hfG _ _ _ h, hG]
    simp only [F.spread_comp_lab hi]
    exact hgp (hex hx) hk

include F' in
/-- The changes in both directions undo each other. -/
theorem leftInverse (hAB : ∀ v, v ∈ B ↔ v ∉ A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hA' : 2 ≤ A.card) (hB' : 2 ≤ B.card)
    {keep : {t : T.Tet // t ∉ range tet} ≃ {t : T'.Tet // t ∉ range tet'}} {f : M → M'}
    {f' : M' → M} (h : ∀ t x p, HasCoordinates T t.1 x p → HasCoordinates T' (keep t).1 x (f p))
    (hf : ∀ i k x p, x ∈ body I A → x (miss i) = 0 → exchange I A B hA x (miss' k) = 0 →
      HasCoordinates T (tet i) (x ∘ lab i) p →
        HasCoordinates T' (tet' k) (exchange I A B hA x ∘ lab' k) (f p))
    (h' : ∀ t x p, HasCoordinates T' t.1 x p → HasCoordinates T (keep.symm t).1 x (f' p))
    (hf' : ∀ i k x p, x ∈ body I B → x (miss' i) = 0 → exchange I B A hB x (miss k) = 0 →
      HasCoordinates T' (tet' i) (x ∘ lab' i) p →
        HasCoordinates T (tet k) (exchange I B A hB x ∘ lab k) (f' p)) :
    Function.LeftInverse f' f := by
  intro p
  obtain ⟨⟨t, x, hx⟩, hp⟩ := Quot.exists_rep (T.homeo.symm p)
  have hp : HasCoordinates T t x p := ⟨hx, by rw [hp, Homeomorph.apply_symm_apply]⟩
  by_cases ht : t ∈ range tet
  · obtain ⟨i, rfl⟩ := ht
    have hX := F.spread_mem hx
    have hi := F.spread_miss i x
    have hxi : spread (lab i) x ∘ lab i = x := funext (spread_apply (F.lab_injective i) x)
    obtain ⟨hY, -⟩ := toRay_exchange hAB hA hB hA' hB' hX
    obtain ⟨v, hv, h0⟩ := hY.2.2.1
    obtain ⟨k, rfl⟩ := F'.exists_miss v hv
    have e := exchange_exchange hAB hA hB hA' hB' hX
    have := hf' k i _ _ hY h0 (by rw [e, hi]) (hf i k _ p hX hi h0 (by rwa [hxi]))
    rw [e, hxi] at this
    exact this.2.symm.trans hp.2
  · have := h' _ _ _ (h ⟨t, ht⟩ x p hp)
    rw [symm_apply_apply] at this
    exact this.2.symm.trans hp.2

end IsFilling

end RefinedNotions.TetrahedralMoves
