/-
Continuous families of complex planes in a coordinate space, their determinant lines and their
atlases.
-/
import Canon.Lemmas.OpenCochains.QuadAtlas
import Canon.Lemmas.OpenCochains.ThomClass
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Lindelof

/-!
# Families of complex planes

A family of complex planes over `B` is a plane in `ℂᴺ` for every point which near every point is
spanned by two continuous vectors.  Its vectors, its pairs of vectors and the Plücker vectors of
its pairs are subspaces of products with `B`; the first is a plane bundle with an atlas and the
last a line bundle with an atlas, the determinant line.

## Main definitions

* `FloerAnalysis.PlaneFamily B N`: the families.
* `FloerAnalysis.PlaneFamily.quadAtlas`, `FloerAnalysis.PlaneFamily.lineAtlas`: the atlases.
-/

open Set TopologicalSpace

noncomputable section

namespace FloerAnalysis

/-- The Plücker vector of two vectors. -/
def plucker {N : ℕ} (u v : Fin N → ℂ) : Fin N → Fin N → ℂ := fun i k => u i * v k - u k * v i

/-- The Plücker vector is bilinear and alternating: on combinations of two vectors it is
multiplied by the determinant. -/
theorem plucker_comb {N : ℕ} (u v : Fin N → ℂ) (a b c d : ℂ) :
    plucker (a • u + b • v) (c • u + d • v) = (a * d - b * c) • plucker u v := by
  funext i k
  simp only [plucker, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The Plücker vector scales with its first argument. -/
theorem plucker_smul_left {N : ℕ} (a : ℂ) (u v : Fin N → ℂ) :
    plucker (a • u) v = a • plucker u v := by
  funext i k
  simp only [plucker, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Plücker vector of two vectors does not vanish exactly when they are independent. -/
theorem plucker_ne_zero_iff {N : ℕ} {u v : Fin N → ℂ} :
    plucker u v ≠ 0 ↔ ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  constructor
  · intro h a b hab
    have e1 := plucker_comb u v a b 0 1
    have e2 := plucker_comb u v 1 0 a b
    rw [hab] at e1 e2
    have p0 : ∀ w : Fin N → ℂ, plucker 0 w = 0 ∧ plucker w 0 = 0 := fun w =>
      ⟨by funext i k; simp [plucker], by funext i k; simp [plucker]⟩
    rw [(p0 _).1, mul_one, mul_zero, sub_zero] at e1
    rw [(p0 _).2, one_mul, zero_mul, sub_zero] at e2
    exact ⟨(smul_eq_zero.1 e1.symm).resolve_right h, (smul_eq_zero.1 e2.symm).resolve_right h⟩
  · intro h hp
    rcases eq_or_ne u 0 with rfl | hu
    · exact one_ne_zero (h 1 0 (by simp)).1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    refine hi (neg_eq_zero.1 (h (v i) (-u i) ?_).2)
    funext k
    have hik := congrFun (congrFun hp i) k
    simp only [plucker, Pi.zero_apply] at hik
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -hik

/-- An injective linear map keeps Plücker vectors from vanishing. -/
theorem plucker_map_ne_zero {N M : ℕ} {L : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ)}
    (hL : Function.Injective L) {u v : Fin N → ℂ} (h : plucker u v ≠ 0) :
    plucker (L u) (L v) ≠ 0 :=
  plucker_ne_zero_iff.2 fun a b hab => plucker_ne_zero_iff.1 h a b
    (hL (by rw [map_add, map_smul, map_smul, hab, map_zero]))

/-- A family of complex planes in `ℂᴺ` over `B`. -/
structure PlaneFamily (B : Type) [TopologicalSpace B] (N : ℕ) where
  /-- The plane at a point. -/
  plane : B → Set (Fin N → ℂ)
  exists_frame : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ e e' : B → Fin N → ℂ,
    ContinuousOn e U ∧ ContinuousOn e' U ∧ ∀ x ∈ U,
      plucker (e x) (e' x) ≠ 0 ∧ plane x = range fun z : ℂ × ℂ => z.1 • e x + z.2 • e' x

namespace PlaneFamily

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] {N : ℕ} (T : PlaneFamily B N)

/-- A frame over an open set together with an entry of its Plücker vector that does not vanish. -/
structure Frame where
  /-- The domain. -/
  dom : Set B
  isOpen : IsOpen dom
  /-- The first vector. -/
  fst : B → Fin N → ℂ
  /-- The second vector. -/
  snd : B → Fin N → ℂ
  continuousOn_fst : ContinuousOn fst dom
  continuousOn_snd : ContinuousOn snd dom
  /-- The first index of the entry. -/
  row : dom → Fin N
  /-- The second index of the entry. -/
  col : dom → Fin N
  row_col_const : ∀ x y, row x = row y ∧ col x = col y
  entry_ne : ∀ x : dom, plucker (fst x) (snd x) (row x) (col x) ≠ 0
  plane_eq : ∀ x ∈ dom, T.plane x = range fun z : ℂ × ℂ => z.1 • fst x + z.2 • snd x

/-- The empty frame. -/
def Frame.empty : T.Frame where
  dom := ∅
  isOpen := isOpen_empty
  fst _ := 0
  snd _ := 0
  continuousOn_fst := continuousOn_empty _
  continuousOn_snd := continuousOn_empty _
  row x := x.2.elim
  col x := x.2.elim
  row_col_const x := x.2.elim
  entry_ne x := x.2.elim
  plane_eq _ hx := hx.elim

/-- Every point has a frame around it. -/
theorem exists_mem_frame (b : B) : ∃ F : T.Frame, b ∈ F.dom := by
  obtain ⟨U, hU, hb, e, e', he, he', h⟩ := T.exists_frame b
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h b hb).1
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hi
  have hc : ContinuousOn (fun x => plucker (e x) (e' x) i k) U := by
    have := fun l => (continuous_apply l).comp_continuousOn he
    have := fun l => (continuous_apply l).comp_continuousOn he'
    simp only [plucker]
    fun_prop
  refine ⟨{ dom := U ∩ (fun x => plucker (e x) (e' x) i k) ⁻¹' ({0}ᶜ : Set ℂ)
            isOpen := hc.isOpen_inter_preimage hU isOpen_compl_singleton
            fst := e
            snd := e'
            continuousOn_fst := he.mono inter_subset_left
            continuousOn_snd := he'.mono inter_subset_left
            row := fun _ => i
            col := fun _ => k
            row_col_const := fun _ _ => ⟨rfl, rfl⟩
            entry_ne := fun x => x.2.2
            plane_eq := fun x hx => (h x hx.1).2 }, hb, hk⟩

/-- Countably many frames cover a second countable base. -/
theorem exists_frames [SecondCountableTopology B] :
    ∃ F : ℕ → T.Frame, ⋃ n, (F n).dom = univ := by
  choose F hF using T.exists_mem_frame
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    fun b => (F b).isOpen.mem_nhds (hF b)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => Frame.empty T, eq_univ_of_forall fun b => ?_⟩
    have hb : b ∈ (univ : Set B) := trivial
    rw [← hcover] at hb
    simp at hb
  · obtain ⟨g, rfl⟩ := hs.exists_eq_range hne
    refine ⟨fun n => F (g n), eq_univ_of_forall fun b => ?_⟩
    have hb : b ∈ (univ : Set B) := trivial
    rw [← hcover] at hb
    simpa using hb

/-- The pull-back of a family along a continuous map. -/
def comap (f : C(B', B)) : PlaneFamily B' N where
  plane b := T.plane (f b)
  exists_frame b := by
    obtain ⟨U, hU, hb, e, e', he, he', h⟩ := T.exists_frame (f b)
    exact ⟨f ⁻¹' U, hU.preimage f.continuous, hb, e ∘ f, e' ∘ f,
      he.comp f.continuous.continuousOn (mapsTo_preimage _ _),
      he'.comp f.continuous.continuousOn (mapsTo_preimage _ _), fun x hx => h _ hx⟩

/-- The vectors of the planes. -/
abbrev Vectors : Type := {p : B × (Fin N → ℂ) // p.2 ∈ T.plane p.1}

/-- The pairs of vectors in one plane. -/
abbrev Pairs : Type :=
  {p : B × (Fin N → ℂ) × (Fin N → ℂ) // p.2.1 ∈ T.plane p.1 ∧ p.2.2 ∈ T.plane p.1}

/-- The determinant line: the Plücker vectors of the pairs. -/
abbrev Line : Type :=
  {p : B × (Fin N → Fin N → ℂ) // ∃ u ∈ T.plane p.1, ∃ v ∈ T.plane p.1, p.2 = plucker u v}

/-- The base point of a vector. -/
def vectorsProj : C(T.Vectors, B) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The base point of a Plücker vector. -/
def lineProj : C(T.Line, B) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The vectors that are not zero. -/
def vectorsNeZero : Set T.Vectors := {p | p.1.2 ≠ 0}

/-- The Plücker vectors that are not zero. -/
def lineNeZero : Set T.Line := {p | p.1.2 ≠ 0}

/-- The pairs of independent vectors. -/
def independent : Set T.Pairs := {p | plucker p.1.2.1 p.1.2.2 ≠ 0}

/-- The determinant of a pair. -/
def det : C(T.Pairs, T.Line) :=
  ⟨fun p => ⟨(p.1.1, plucker p.1.2.1 p.1.2.2), _, p.2.1, _, p.2.2, rfl⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun i => continuous_pi
      fun k => by
        have h1 : Continuous fun p : T.Pairs => p.1.2.1 :=
          (continuous_fst.comp continuous_snd).comp continuous_subtype_val
        have h2 : Continuous fun p : T.Pairs => p.1.2.2 :=
          (continuous_snd.comp continuous_snd).comp continuous_subtype_val
        have := fun l => (continuous_apply l).comp h1
        have := fun l => (continuous_apply l).comp h2
        simp only [plucker]
        fun_prop)).subtype_mk _⟩

/-- The determinant respects independence. -/
theorem mapsTo_det : MapsTo T.det T.independent T.lineNeZero := fun _ h => h

variable {T}

namespace Frame

variable (F : T.Frame)

/-- The frame spans the planes on its domain. -/
theorem mem_plane (x : F.dom) (z : ℂ × ℂ) : z.1 • F.fst x + z.2 • F.snd x ∈ T.plane x := by
  rw [F.plane_eq x x.2]
  exact ⟨z, rfl⟩

/-- The first coordinate of a vector of a plane, read by Cramer's rule. -/
theorem coord_fst (x : F.dom) (z : ℂ × ℂ) :
    plucker (z.1 • F.fst x + z.2 • F.snd x) (F.snd x) (F.row x) (F.col x) /
      plucker (F.fst x) (F.snd x) (F.row x) (F.col x) = z.1 := by
  rw [div_eq_iff (F.entry_ne x)]
  simp only [plucker, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The second coordinate of a vector of a plane, read by Cramer's rule. -/
theorem coord_snd (x : F.dom) (z : ℂ × ℂ) :
    plucker (F.fst x) (z.1 • F.fst x + z.2 • F.snd x) (F.row x) (F.col x) /
      plucker (F.fst x) (F.snd x) (F.row x) (F.col x) = z.2 := by
  rw [div_eq_iff (F.entry_ne x)]
  simp only [plucker, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- An entry of the Plücker vector of the frame, in a variable point of the domain. -/
theorem continuous_entry {Z : Type} [TopologicalSpace Z] {x : Z → F.dom} (_hx : Continuous x)
    {u v : Z → Fin N → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun p => plucker (u p) (v p) (F.row (x p)) (F.col (x p)) := by
  rcases isEmpty_or_nonempty Z with _ | ⟨⟨p₀⟩⟩
  · exact continuous_of_discreteTopology
  · have h : ∀ p, F.row (x p) = F.row (x p₀) ∧ F.col (x p) = F.col (x p₀) :=
      fun p => F.row_col_const _ _
    simp only [fun p => (h p).1, fun p => (h p).2, plucker]
    have := fun l => (continuous_apply l).comp hu
    have := fun l => (continuous_apply l).comp hv
    fun_prop

/-- The first vector of the frame, in a variable point of the domain. -/
theorem continuous_fst' : Continuous fun x : F.dom => F.fst x := F.continuousOn_fst.domRestrict

/-- The second vector of the frame, in a variable point of the domain. -/
theorem continuous_snd' : Continuous fun x : F.dom => F.snd x := F.continuousOn_snd.domRestrict

/-- The chart of the vectors given by a frame. -/
def vectorsChart : F.dom × (ℂ × ℂ) ≃ₜ ↥(T.vectorsProj ⁻¹' F.dom) where
  toFun p := ⟨⟨(p.1.1, p.2.1 • F.fst p.1 + p.2.2 • F.snd p.1), F.mem_plane p.1 p.2⟩, p.1.2⟩
  invFun q := (⟨q.1.1.1, q.2⟩,
    (plucker q.1.1.2 (F.snd q.1.1.1) (F.row ⟨q.1.1.1, q.2⟩) (F.col ⟨q.1.1.1, q.2⟩) /
      plucker (F.fst q.1.1.1) (F.snd q.1.1.1) (F.row ⟨q.1.1.1, q.2⟩) (F.col ⟨q.1.1.1, q.2⟩),
    plucker (F.fst q.1.1.1) q.1.1.2 (F.row ⟨q.1.1.1, q.2⟩) (F.col ⟨q.1.1.1, q.2⟩) /
      plucker (F.fst q.1.1.1) (F.snd q.1.1.1) (F.row ⟨q.1.1.1, q.2⟩) (F.col ⟨q.1.1.1, q.2⟩)))
  left_inv p := Prod.ext (Subtype.ext rfl) (Prod.ext (F.coord_fst p.1 p.2) (F.coord_snd p.1 p.2))
  right_inv q := by
    obtain ⟨⟨⟨x, u⟩, hu⟩, hx⟩ := q
    change x ∈ F.dom at hx
    change u ∈ T.plane x at hu
    rw [F.plane_eq x hx] at hu
    obtain ⟨z, rfl⟩ := hu
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    simp only [F.coord_fst ⟨x, hx⟩ z, F.coord_snd ⟨x, hx⟩ z]
  continuous_toFun := by
    refine (((continuous_subtype_val.comp continuous_fst).prodMk ?_).subtype_mk _).subtype_mk _
    exact ((continuous_fst.comp continuous_snd).smul
      (F.continuous_fst'.comp continuous_fst)).add
      ((continuous_snd.comp continuous_snd).smul (F.continuous_snd'.comp continuous_fst))
  continuous_invFun := by
    have hx : Continuous fun q : ↥(T.vectorsProj ⁻¹' F.dom) => (⟨q.1.1.1, q.2⟩ : F.dom) :=
      ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    have hu : Continuous fun q : ↥(T.vectorsProj ⁻¹' F.dom) => q.1.1.2 :=
      (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
    exact hx.prodMk (((F.continuous_entry hx hu (F.continuous_snd'.comp hx)).div₀
      (F.continuous_entry hx (F.continuous_fst'.comp hx) (F.continuous_snd'.comp hx))
        fun q => F.entry_ne ⟨q.1.1.1, q.2⟩).prodMk
      ((F.continuous_entry hx (F.continuous_fst'.comp hx) hu).div₀
      (F.continuous_entry hx (F.continuous_fst'.comp hx) (F.continuous_snd'.comp hx))
        fun q => F.entry_ne ⟨q.1.1.1, q.2⟩))

/-- A vector in the chart is zero exactly when its coordinates are. -/
theorem comb_eq_zero_iff (x : F.dom) (z : ℂ × ℂ) :
    z.1 • F.fst x + z.2 • F.snd x = 0 ↔ z = 0 := by
  refine ⟨fun h => Prod.ext ?_ ?_, fun h => by simp [h]⟩
  · rw [← F.coord_fst x z, h]
    simp [plucker]
  · rw [← F.coord_snd x z, h]
    simp [plucker]

/-- The line of the frame. -/
theorem exists_eq_smul (x : F.dom) {M : Fin N → Fin N → ℂ}
    (hM : ∃ u ∈ T.plane x, ∃ v ∈ T.plane x, M = plucker u v) :
    ∃ z : ℂ, M = z • plucker (F.fst x) (F.snd x) := by
  rw [F.plane_eq x x.2] at hM
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := hM
  exact ⟨_, plucker_comb _ _ _ _ _ _⟩

/-- The chart of the determinant line given by a frame. -/
def lineChart : F.dom × ℂ ≃ₜ ↥(T.lineProj ⁻¹' F.dom) where
  toFun p := ⟨⟨(p.1.1, p.2 • plucker (F.fst p.1) (F.snd p.1)),
    p.2 • F.fst p.1, by simpa using F.mem_plane p.1 (p.2, 0),
    F.snd p.1, by simpa using F.mem_plane p.1 (0, 1), (plucker_smul_left _ _ _).symm⟩, p.1.2⟩
  invFun q := (⟨q.1.1.1, q.2⟩, q.1.1.2 (F.row ⟨q.1.1.1, q.2⟩) (F.col ⟨q.1.1.1, q.2⟩) /
      plucker (F.fst q.1.1.1) (F.snd q.1.1.1) (F.row ⟨q.1.1.1, q.2⟩) (F.col ⟨q.1.1.1, q.2⟩))
  left_inv p := Prod.ext (Subtype.ext rfl) (mul_div_cancel_right₀ _ (F.entry_ne p.1))
  right_inv q := by
    obtain ⟨⟨⟨x, M⟩, hM⟩, hx⟩ := q
    change x ∈ F.dom at hx
    obtain ⟨z, hz⟩ := F.exists_eq_smul ⟨x, hx⟩ hM
    change M = _ at hz
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    simp only [hz, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (F.entry_ne ⟨x, hx⟩)]
  continuous_toFun := by
    refine (((continuous_subtype_val.comp continuous_fst).prodMk ?_).subtype_mk _).subtype_mk _
    have h1 : ∀ l, Continuous fun p : F.dom × ℂ => F.fst p.1 l := fun l =>
      (continuous_apply l).comp (F.continuous_fst'.comp continuous_fst)
    have h2 : ∀ l, Continuous fun p : F.dom × ℂ => F.snd p.1 l := fun l =>
      (continuous_apply l).comp (F.continuous_snd'.comp continuous_fst)
    refine continuous_pi fun i => continuous_pi fun k => ?_
    simp only [plucker, Pi.smul_apply, smul_eq_mul]
    fun_prop
  continuous_invFun := by
    have hx : Continuous fun q : ↥(T.lineProj ⁻¹' F.dom) => (⟨q.1.1.1, q.2⟩ : F.dom) :=
      ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    refine hx.prodMk (Continuous.div₀ ?_
      (F.continuous_entry hx (F.continuous_fst'.comp hx) (F.continuous_snd'.comp hx))
        fun q => F.entry_ne ⟨q.1.1.1, q.2⟩)
    rcases isEmpty_or_nonempty ↥(T.lineProj ⁻¹' F.dom) with _ | ⟨⟨q₀⟩⟩
    · exact continuous_of_discreteTopology
    · have h : ∀ q : ↥(T.lineProj ⁻¹' F.dom),
          F.row ⟨q.1.1.1, q.2⟩ = F.row ⟨q₀.1.1.1, q₀.2⟩ ∧
            F.col ⟨q.1.1.1, q.2⟩ = F.col ⟨q₀.1.1.1, q₀.2⟩ := fun q => F.row_col_const _ _
      simp only [fun q => (h q).1, fun q => (h q).2]
      exact (continuous_apply _).comp ((continuous_apply _).comp
        ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val))

end Frame

variable (T)

/-- Frames covering the base. -/
def frames [SecondCountableTopology B] : ℕ → T.Frame := T.exists_frames.choose

/-- The chosen frames cover the base. -/
theorem iUnion_frames [SecondCountableTopology B] : ⋃ n, (T.frames n).dom = univ :=
  T.exists_frames.choose_spec

/-- The atlas of the bundle of vectors. -/
def quadAtlas [SecondCountableTopology B] :
    OpenCochains.QuadAtlas T.vectorsProj T.vectorsNeZero where
  U n := (T.frames n).dom
  isOpen n := (T.frames n).isOpen
  cover := T.iUnion_frames
  chart n := (T.frames n).vectorsChart
  proj_chart _ _ := rfl
  mem_iff n p := ((T.frames n).comb_eq_zero_iff p.1 p.2).not
  change i k x hi hk := by
    obtain ⟨a, ha⟩ : (T.frames k).fst x ∈ range fun z : ℂ × ℂ =>
        z.1 • (T.frames i).fst x + z.2 • (T.frames i).snd x := by
      rw [← (T.frames i).plane_eq x hi]
      simpa using (T.frames k).mem_plane ⟨x, hk⟩ (1, 0)
    obtain ⟨c, hc⟩ : (T.frames k).snd x ∈ range fun z : ℂ × ℂ =>
        z.1 • (T.frames i).fst x + z.2 • (T.frames i).snd x := by
      rw [← (T.frames i).plane_eq x hi]
      simpa using (T.frames k).mem_plane ⟨x, hk⟩ (0, 1)
    simp only at ha hc
    have hL : ∀ z : ℂ × ℂ, z.1 • (T.frames k).fst x + z.2 • (T.frames k).snd x =
        (z.1 • a + z.2 • c).1 • (T.frames i).fst x +
          (z.1 • a + z.2 • c).2 • (T.frames i).snd x := fun z => by
      rw [← ha, ← hc]
      simp only [smul_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        add_smul, smul_smul]
      abel
    refine ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight a +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight c, ?_,
      fun z => Subtype.ext (Prod.ext rfl (hL z))⟩
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    refine ((T.frames k).comb_eq_zero_iff ⟨x, hk⟩ z).1 ?_
    change z.1 • a + z.2 • c = 0 at hz
    rw [hL z, hz]
    simp

/-- The atlas of the determinant line. -/
def lineAtlas [SecondCountableTopology B] :
    OpenCochains.LineAtlas T.lineProj T.lineNeZero where
  U n := (T.frames n).dom
  isOpen n := (T.frames n).isOpen
  cover := T.iUnion_frames
  chart n := (T.frames n).lineChart
  proj_chart _ _ := rfl
  mem_iff n p := (smul_eq_zero_iff_left fun h =>
    (T.frames n).entry_ne p.1 (congrFun (congrFun h _) _)).not
  change i k x hi hk := by
    obtain ⟨g, hg⟩ := (T.frames i).exists_eq_smul ⟨x, hi⟩
      ⟨_, by simpa using (T.frames k).mem_plane ⟨x, hk⟩ (1, 0),
        _, by simpa using (T.frames k).mem_plane ⟨x, hk⟩ (0, 1), rfl⟩
    refine ⟨g, fun h => (T.frames k).entry_ne ⟨x, hk⟩ ?_, fun z => Subtype.ext (Prod.ext rfl ?_)⟩
    · simp only at hg
      simp [hg, h]
    · show z • plucker ((T.frames k).fst x) ((T.frames k).snd x) = _
      simp only at hg
      rw [hg, smul_smul, mul_comm]
      rfl

end PlaneFamily

end FloerAnalysis

end
