/-
A2 webs drawn in the disc.
-/
import Canon.Lemmas.Skein.Spider.A2.DiskImage
import Canon.Lemmas.Skein.Spider.A2.Faces
import Canon.Lemmas.Skein.Spider.Drawing.Isotopy
import Canon.Lemmas.Skein.Spider.Drawing.SmallFaces
import Mathlib.Data.List.GetD

/-!
# A2 webs drawn in the disc

An A2 web without lower ends is drawn in the lower half plane, which is the disc less a point of the
rim. The drawing is a bipartite trivalent graph, and it is non-elliptic in the sense of the source
exactly when the web is non-elliptic.

When the web is non-elliptic, each internal face has six vertices, and these give six edges: three
vertices of one sign have two each. A loop, a bigon or a square in the web is seen as an internal
face with one, two or four edges.

## Main results

* `Skein.A2Layers.isA2BipartiteWeb_image`: A2 webs are drawn as bipartite webs.
* `Skein.A2.isNonElliptic_iff_isA2NonEllipticWeb`: non-elliptic webs in the half plane and in the
  disc.
-/

open Set Metric Topology

namespace Skein.A2Layers

open PlanarWebSignature WebDrawing

variable {s : List A2.signature.Colour} (d : A2.signature.Web [] s)

/-- The sign of a strand. -/
def sign (L i : ℕ) : ℤˣ := (levelWord [] d.1 L).getD i 1

/-- The pieces of an A2 web. -/
theorem lower_upper (j : ℕ) (hj : j < (numbers d).length) :
    (numbers d).lower j = 0 ∧ (numbers d).upper j = 2 ∨
      (numbers d).lower j = 2 ∧ (numbers d).upper j = 0 ∨
        (numbers d).lower j = 0 ∧ (numbers d).upper j = 3 := by
  have hx : d.1[j]? = some d.1[j] := List.getElem?_eq_getElem hj
  simp only [numbers, hx, Option.elim_some]
  rcases d.1[j].2.1 with e | e | e <;> simp [Piece.dom, Piece.cod, A2.signature]

/-- The signs of the strands. -/
theorem sign_succ (j : ℕ) (hj : j < (numbers d).length) :
    (∀ i < (numbers d).left j, sign d (j + 1) i = sign d j i) ∧
    (∀ i, (numbers d).left j ≤ i →
      sign d (j + 1) (i + (numbers d).upper j) = sign d j (i + (numbers d).lower j)) ∧
    ((numbers d).upper j = 2 → sign d (j + 1) ((numbers d).left j + 1) =
      -sign d (j + 1) ((numbers d).left j)) ∧
    ((numbers d).lower j = 2 → sign d j ((numbers d).left j + 1) = -sign d j ((numbers d).left j)) ∧
    ((numbers d).upper j = 3 → ∀ r < 3, sign d (j + 1) ((numbers d).left j + r) =
      sign d (j + 1) ((numbers d).left j)) := by
  have hx : d.1[j]? = some d.1[j] := List.getElem?_eq_getElem hj
  have hw : levelWord [] d.1 j = _ := levelWord_eq d.2 hx
  have hw' : levelWord [] d.1 (j + 1) = d.1[j].1 ++ d.1[j].2.1.cod ++ d.1[j].2.2 := by
    simp [levelWord, hx]
  simp only [numbers, hx, Option.elim_some, sign, hw, hw']
  generalize d.1[j] = x
  obtain ⟨l, p, r⟩ := x
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun hu => ?_, fun hl => ?_, fun hu i hi => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ hi,
      List.getD_append _ _ _ _ hi]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    congr 1
    simp
    omega
  · rcases p with e | e | e <;> simp [Piece.cod, A2.signature] at hu ⊢
  · rcases p with e | e | e <;> simp [Piece.dom, A2.signature] at hl ⊢
  · rcases p with e | e | e <;> simp [Piece.cod, A2.signature] at hu ⊢
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp

/-- The pieces of an A2 web have two ends or are vertices. -/
theorem isTrivalent_numbers : (numbers d).IsTrivalent := lower_upper d

/-- The signs go on along the edges. -/
theorem isEdgeColouring_sign : (numbers d).IsEdgeColouring Neg.neg (sign d) := fun j hj =>
  have h := sign_succ d j hj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

variable {d} {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}

variable (d) in
/-- The vertices of the drawing. -/
theorem vertices_numbers : (numbers d).vertices = nodes d.1 := by
  ext z
  rw [mem_nodes_iff]
  constructor
  · rintro ⟨j, hj, hu, rfl⟩
    have hx : d.1[j]? = some d.1[j] := List.getElem?_eq_getElem hj
    refine ⟨j, d.1[j], ?_⟩
    simp only [numbers, hx, Option.elim_some] at hu
    generalize d.1[j] = x at hx hu
    obtain ⟨l, p, r⟩ := x
    rcases p with e | e | e <;> simp [Piece.cod] at hu
    exact ⟨e, hx, rfl, rfl⟩
  · rintro ⟨j, x, v, hx, hv, rfl⟩
    refine ⟨j, (List.getElem?_eq_some_iff.1 hx).1, ?_, rfl⟩
    simp [numbers, hx, hv, Piece.cod, A2.signature]

/-- The drawing of an A2 web in the disc is a bipartite web. -/
theorem isA2BipartiteWeb_image (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (hk : ∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length)) :
    Kuperberg.IsA2BipartiteWeb (Kuperberg.a2Word s) (φ '' drawing d.1) := by
  have hW := isTrivalent_numbers d
  have hw : (numbers d).width (numbers d).length = s.length :=
    congrArg List.length (levelWord_length d.2)
  have hsg := isEdgeColouring_sign d
  have hv := fun j hj => (sign_succ d j hj).2.2.2.2
  have ht : ∀ k : Fin s.length, sign d (numbers d).length k = s[k] := fun k => by
    rw [sign, show levelWord [] d.1 (numbers d).length = s from levelWord_length d.2]
    exact List.getD_eq_getElem _ _ k.2
  rw [drawing_eq]
  generalize numbers d = W at hW hw hsg hv ht ⊢
  have hmid {k : ℕ} (hk : k < s.length) : (W.length, k) ∈ W.strandIndex := ⟨le_rfl, hw ▸ hk⟩
  have hmid' (k : ℕ) : W.mid (W.length, k) = k :=
    Complex.ext (by simp [WebDrawing.Numbers.mid])
      (by simp [WebDrawing.Numbers.mid, WebDrawing.Numbers.height_length])
  refine ⟨isTrivalentDiskGraph_image hW hs hi hr, ?_, ?_⟩
  · ext u
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hu⟩
      have h0 := (hr z (hW.drawing_subset hz)).1 (mem_sphere_zero_iff_norm.1 hu)
      obtain ⟨i, hi, h⟩ := WebDrawing.Numbers.exists_strand (L := W.length) hz
        (.inr (by rw [h0, WebDrawing.Numbers.height_length]; norm_num))
        (by rw [h0, WebDrawing.Numbers.height_length]; norm_num)
      rw [h0, WebDrawing.Numbers.height_length, sub_zero, WebDrawing.Numbers.strand,
        strand_of_nonneg le_rfl, sub_zero, one_mul, zero_mul, add_zero] at h
      obtain rfl : z = i := Complex.ext h h0
      exact ⟨⟨i, hw ▸ hi⟩, (hk i (hw ▸ hi)).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k, ?_, hk k k.2⟩, ?_⟩
      · rw [← hmid']
        exact (WebDrawing.Numbers.mid_mem (hmid k.2)).1
      · refine mem_sphere_zero_iff_norm.2 (Eq.trans (congrArg norm (hk k k.2).symm) ?_)
        exact (hr k (by simp)).2 (by simp)
  · let P : Fin s.length → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * k / s.length)
    let f : {j // j < W.length ∧ W.upper j = 3} ⊕ Fin s.length → ℂ :=
      Sum.elim (fun j => φ (W.point j)) P
    let u : {j // j < W.length ∧ W.upper j = 3} ⊕ Fin s.length → ℤˣ :=
      Sum.elim (fun j => sign d (j + 1) (W.left j)) fun k => -s[k]
    have hP (k : Fin s.length) : P k = φ k := (hk k k.2).symm
    have hpt {j : ℕ} (hj : j < W.length) : W.point j ∈ φ.source :=
      hs (WebDrawing.Numbers.height_add_one_nonpos hj)
    have hre (k : ℕ) : (k : ℂ) ∈ φ.source := hs (by simp)
    have hf : Function.Injective f := by
      refine Function.Injective.sumElim (fun j j' h => ?_) (fun k k' h => ?_) fun j k h => ?_
      · have h := congrArg Complex.im (φ.injOn (hpt j.2.1) (hpt j'.2.1) h)
        simp only [WebDrawing.Numbers.point, add_left_inj] at h
        exact Subtype.ext (le_antisymm (WebDrawing.Numbers.height_le_height.1 h.le)
          (WebDrawing.Numbers.height_le_height.1 h.ge))
      · rw [hP, hP] at h
        exact Fin.ext (by exact_mod_cast φ.injOn (hre k) (hre k') h)
      · rw [hP] at h
        have h := congrArg Complex.im (φ.injOn (hpt j.2.1) (hre k) h)
        have h : W.height j + 1 = W.height W.length := by
          rw [WebDrawing.Numbers.height_length]
          exact Eq.trans h (Complex.natCast_im _)
        have h₁ : W.height j < W.height W.length := by linarith
        have h₂ : W.height W.length < W.height (j + 1) := by
          rw [WebDrawing.Numbers.height_succ]
          linarith
        rw [WebDrawing.Numbers.height_lt_height] at h₁ h₂
        omega
    have hu (x) : Function.extend f (fun x => SignType.sign (u x : ℤ)) 0 (f x) =
        SignType.sign (u x : ℤ) := hf.extend_apply _ _ _
    refine ⟨Function.extend f (fun x => SignType.sign (u x : ℤ)) 0, fun k => ?_, ?_⟩
    · refine (hu (.inr k)).trans ?_
      change SignType.sign ((-s[k] : ℤˣ) : ℤ) = -SignType.sign ((s[k] : ℤˣ) : ℤ)
      rw [Units.val_neg, Left.sign_neg]
    · rw [WebDrawing.diskEdges_image hW hs hi hr]
      rintro _ ⟨E, hE, rfl⟩
      have hend {q : ℂ} : q ∈ closure (φ '' E) \ φ '' E ∪ φ '' E ∩ sphere 0 1 ↔
          (∃ j : {j // j < W.length ∧ W.upper j = 3}, q = f (.inl j) ∧
            ∃ r < 3, W.edge (j + 1, W.left j + r) = E) ∨
          ∃ k : Fin s.length, q = f (.inr k) ∧ W.edge (W.length, k) = E := by
        rw [WebDrawing.mem_ends_iff hW hs hr hE, hw]
        refine or_congr ⟨fun ⟨j, hj, hu, h⟩ => ⟨⟨j, hj, hu⟩, h⟩, fun ⟨j, h⟩ => ⟨j, j.2.1, j.2.2, h⟩⟩
          ⟨fun ⟨k, hk, e, h⟩ => ⟨⟨k, hk⟩, e.trans (hP ⟨k, hk⟩).symm, h⟩,
            fun ⟨k, e, h⟩ => ⟨k, k.2, e.trans (hP k), h⟩⟩
      intro ends q hq
      by_contra! hne
      obtain ⟨x, rfl⟩ : ∃ x, q = f x := by
        obtain ⟨j, h, -⟩ | ⟨k, h, -⟩ := hend.1 hq
        exacts [⟨_, h⟩, ⟨_, h⟩]
      have hux {y} (hy : f y ∈ closure (φ '' E) \ φ '' E ∪ φ '' E ∩ sphere 0 1) : u y = u x := by
        have h := hne _ hy
        rw [hu, hu] at h
        rcases Int.units_eq_one_or (u x) with e | e <;>
          rcases Int.units_eq_one_or (u y) with e' | e' <;> simp [e, e'] at h ⊢
      have hg := (WebDrawing.Numbers.isEdgeColouring_edge hW).comp (· = E)
      obtain ⟨h₁, h₂⟩ := WebDrawing.Numbers.not_of_forall_sign_eq hW hsg hg (ε := u x)
        (fun j hj hu' i hi h => by
          rw [hv j hj hu' i hi]
          exact hux (y := .inl ⟨j, hj, hu'⟩) (hend.2 (.inl ⟨_, rfl, i, hi, h⟩)))
        fun k hk h => by
          rw [← hux (y := .inr ⟨k, hw ▸ hk⟩) (hend.2 (.inr ⟨_, rfl, h⟩))]
          exact (ht ⟨k, hw ▸ hk⟩).trans (neg_neg _).symm
      obtain ⟨j, -, i, hi, h⟩ | ⟨k, -, h⟩ := hend.1 hq
      exacts [h₁ j j.2.1 j.2.2 i hi h, h₂ k (k.2.trans_eq hw.symm) h]

/-- A non-elliptic web is drawn in the disc as a non-elliptic web. -/
theorem isA2NonEllipticWeb_image (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (hk : ∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length))
    (hd : A2.IsNonElliptic (Quot.mk _ d)) :
    Kuperberg.IsA2NonEllipticWeb (Kuperberg.a2Word s) (φ '' drawing d.1) := by
  refine ⟨isA2BipartiteWeb_image hs hi hr hk, ?_⟩
  rw [A2.isNonElliptic_iff_sides, ← vertices_numbers] at hd
  rw [drawing_eq] at hd ⊢
  exact fun x hx hdis => WebDrawing.six_le_ncard_diskEdges (isTrivalent_numbers d) hs hp hi hr
    (fun q hq hF => WebDrawing.Numbers.six_le_ncard_edges
      (isTrivalent_numbers d) (isEdgeColouring_sign d) (fun j hj => (sign_succ d j hj).2.2.2.2)
      hq hF (hd q hq hF)) hx hdis

/-! ### Loops, bigons and squares -/

/-- The pieces of a part of a web. -/
theorem hasPieces {l r : List A2.signature.Colour} {below above x : List A2.signature.Layer}
    (h : d.1 = below ++ whiskLayers l r x ++ above) : (numbers d).HasPieces below.length l.length
      (x.map fun y => (y.1.length, y.2.1.dom.length, y.2.1.cod.length)) := by
  intro k hk
  have hk' := hk
  rw [List.length_map] at hk'
  have e : d.1[below.length + k]? = some (l ++ x[k].1, x[k].2.1, x[k].2.2 ++ r) := by
    rw [h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [whiskLayers] using hk')]
    simp [whiskLayers, hk']
  exact ⟨(List.getElem?_eq_some_iff.1 e).1, by simp [numbers, e]⟩

/-- The inside of a loop. -/
theorem isInnerFace_loop :
    WebDrawing.Numbers.IsInnerFace [(0, 0, 2), (0, 2, 0)] {(1, 1)} {(1, 0)} := by
  refine ⟨by simp, by simp, fun k hk => ?_, fun E hE => ?_⟩
  · have hk : k < 2 := hk
    interval_cases k <;> refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp at hi ⊢ <;> omega
  · have h₀ := hE 0 (by simp)
    simp at h₀ ⊢
    grind

/-- The inside of a bigon. -/
theorem isInnerFace_bigon : WebDrawing.Numbers.IsInnerFace
    [(1, 0, 3), (0, 2, 0), (2, 0, 3), (1, 2, 0), (0, 2, 0)]
    {(1, 3), (2, 1), (3, 1), (3, 3), (4, 1)} {(1, 2), (1, 3)} := by
  refine ⟨by simp, by simp, fun k hk => ?_, fun E hE => ?_⟩
  · have hk : k < 5 := hk
    interval_cases k <;> refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp at hi ⊢ <;> omega
  · have h₁ := hE 1 (by simp)
    have h₂ := hE 2 (by simp)
    have h₃ := hE 3 (by simp)
    have h₄ := hE 4 (by simp)
    simp at h₁ h₂ h₃ h₄ ⊢
    grind

/-- The inside of a square. -/
theorem isInnerFace_square : WebDrawing.Numbers.IsInnerFace
    [(0, 0, 3), (3, 0, 3), (2, 2, 0), (2, 0, 3), (5, 0, 3), (4, 2, 0), (1, 2, 0), (3, 2, 0)]
    {(1, 2), (2, 2), (2, 4), (3, 2), (4, 2), (4, 5), (5, 2), (5, 5), (5, 8), (6, 2), (6, 6), (7, 4)}
    {(1, 1), (1, 2), (2, 4), (4, 4)} := by
  refine ⟨by simp, by simp, fun k hk => ?_, fun E hE => ?_⟩
  · have hk : k < 8 := hk
    interval_cases k <;> refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp at hi ⊢ <;> omega
  · have h₁ := hE 1 (by simp)
    have h₂ := hE 2 (by simp)
    have h₃ := hE 3 (by simp)
    have h₄ := hE 4 (by simp)
    have h₅ := hE 5 (by simp)
    have h₆ := hE 6 (by simp)
    have h₇ := hE 7 (by simp)
    simp at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
    grind

/-- A web with a loop, a bigon or a square is not drawn as a non-elliptic web. -/
theorem not_isA2NonEllipticWeb_image (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    {l r : List A2.signature.Colour} {below above x : List A2.signature.Layer} {e : ℤˣ}
    (h : d.1 = below ++ whiskLayers l r x ++ above)
    (hx : x = A2.loopLayers e ∨ x = A2.bigonLayers e ∨ x = A2.squareLayers e) :
    ¬ Kuperberg.IsA2NonEllipticWeb (Kuperberg.a2Word s) (φ '' drawing d.1) := by
  rintro ⟨-, h6⟩
  rw [drawing_eq] at h6
  obtain ⟨S, T, hS, hT⟩ : ∃ S T, WebDrawing.Numbers.IsInnerFace
      (x.map fun y => (y.1.length, y.2.1.dom.length, y.2.1.cod.length)) S T ∧ T.card < 6 := by
    rcases hx with rfl | rfl | rfl
    exacts [⟨_, _, isInnerFace_loop, by decide⟩, ⟨_, _, isInnerFace_bigon, by decide⟩,
      ⟨_, _, isInnerFace_square, by decide⟩]
  obtain ⟨x, hx, hx', hle⟩ :=
    (hasPieces h).exists_ncard_diskEdges_le (isTrivalent_numbers d) hs hp hi hr hS
  exact absurd ((h6 x hx hx').trans hle) (by omega)

/-- **Non-elliptic webs are those of the source.** A web is non-elliptic exactly when its drawing in
the disc is a non-elliptic web. -/
theorem _root_.Skein.A2.isNonElliptic_iff_isA2NonEllipticWeb (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hp : ‖p‖ = 1) (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (hk : ∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length)) :
    A2.IsNonElliptic (Quot.mk _ d) ↔
      Kuperberg.IsA2NonEllipticWeb (Kuperberg.a2Word s) (φ '' drawing d.1) := by
  refine ⟨isA2NonEllipticWeb_image hs hp hi hr hk, fun h d' hd' e => ?_⟩
  have key {u v : List A2.signature.Colour} {w : A2.signature.Web u v}
      (hw : w.1 = A2.loopLayers e ∨ w.1 = A2.bigonLayers e ∨ w.1 = A2.squareLayers e) :
      ¬ Contains d' w := by
    rintro ⟨l, r, below, above, d'', -, -, e', hd''⟩
    refine not_isA2NonEllipticWeb_image hs hp hi hr e' hw (h.of_isotopic ?_)
    refine (Kuperberg.isIsotopicRelBoundary_image_iff hs hp hi hr
      (fun _ => im_nonpos_of_mem_drawing) fun _ => im_nonpos_of_mem_drawing).2
      (Isotopic.exists_homeomorph ?_)
    exact (Quot.eqvGen_exact hd'.symm).trans _ _ _ hd''
  exact ⟨key (.inl rfl), key (.inr (.inl rfl)), key (.inr (.inr rfl))⟩

end Skein.A2Layers
