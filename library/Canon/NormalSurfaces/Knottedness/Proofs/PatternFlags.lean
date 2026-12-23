import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.CapEdges

/-!
# The flags of a pattern on a complex of tetrahedra

A flag of a pattern is a point on the rim of a triangle seen from a tetrahedron at it. Changing
the end of the arc, the triangle and the tetrahedron makes the surface of the pattern a surface
given by flags, with its points, arcs and curves as vertices, sides and polygons. So the surface
of a connected acyclic pattern with boundary is a disc given by flags, hence simply connected.

## Main definitions

* `Knottedness.Flag` with `flagEnd`, `flagTriangle`, `flagTet`.

## Main results

* `Knottedness.eulerChar_flags`.
* `Knottedness.exists_pointPotential`: values on the flags of an acyclic connected
  pattern with boundary come from values at its points.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Canon Canon.TetraComplex Canon.TetraComplex.Pattern

/-- The other member of a set of two, or the member itself where it is alone. -/
noncomputable def swapIn {α : Type*} (A : Finset α) (a : α) : α :=
  open Classical in if h : ∃ b ∈ A, b ≠ a then h.choose else a

/-- The other member is one. -/
theorem swapIn_mem {α : Type*} {A : Finset α} {a : α} (ha : a ∈ A) : swapIn A a ∈ A := by
  unfold swapIn
  split
  · next h => exact h.choose_spec.1
  · exact ha

/-- In a set of at most two it is the only other one. -/
theorem swapIn_eq {α : Type*} {A : Finset α} (hA : A.card ≤ 2) {a b : α} (ha : a ∈ A) (hb : b ∈ A)
    (hne : b ≠ a) : swapIn A a = b := by
  classical
  have h : ∃ c ∈ A, c ≠ a := ⟨b, hb, hne⟩
  rw [swapIn, dif_pos h]
  by_contra hcb
  have : ({a, b, h.choose} : Finset α).card ≤ A.card := Finset.card_le_card (by
    simp [Finset.insert_subset_iff, ha, hb, h.choose_spec.1])
  rw [Finset.card_insert_of_notMem (by simp [hne.symm, Ne.symm h.choose_spec.2]),
    Finset.card_pair (Ne.symm hcb)] at this
  omega

/-- Twice gives the member back. -/
theorem swapIn_swapIn {α : Type*} {A : Finset α} (hA : A.card ≤ 2) {a : α} (ha : a ∈ A) :
    swapIn A (swapIn A a) = a := by
  by_cases h : swapIn A a = a
  · rw [h, h]
  · exact swapIn_eq hA (swapIn_mem ha) ha (Ne.symm h)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} (P : K.Pattern)

/-- The incidences of a pattern seen from the tetrahedra at their triangles. -/
def flagSet : Finset (Finset V × Finset V × Finset V × ℤ) :=
  {q ∈ K.tets ×ˢ P.incidences | q.2.1 ⊆ q.1}

/-- A flag: an incidence seen from a tetrahedron at its triangle. -/
abbrev Flag : Type _ := {q // q ∈ (flagSet P)}

variable {P}

/-- Membership in the flags. -/
theorem mem_flagSet {s F : Finset V} {x : Finset V × ℤ} :
    (s, F, x) ∈ (flagSet P) ↔ s ∈ K.tetsAt F ∧ P.IsIncidence F x := by
  simp [flagSet, mem_incidences, tetsAt, and_assoc, and_comm]

/-- A flag of a pattern. -/
theorem flag_spec (p : (Flag P)) : p.1.1 ∈ K.tetsAt p.1.2.1 ∧ P.IsIncidence p.1.2.1 p.1.2.2 :=
  mem_flagSet.1 p.2

/-- The triangles of a tetrahedron at a point. -/
def sideTriangles (K : TetraComplex V) (s e : Finset V) : Finset (Finset V) :=
  {F ∈ K.trianglesAt e | F ⊆ s}

/-- They are two. -/
theorem card_sideTriangles (p : (Flag P)) :
    (sideTriangles K p.1.1 p.1.2.2.1).card = 2 ∧
      p.1.2.1 ∈ sideTriangles K p.1.1 p.1.2.2.1 := by
  obtain ⟨hs, hi⟩ := flag_spec p
  obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
  exact ⟨sum_trianglesAt_in (Finset.mem_filter.2 ⟨hs, hi.2.2.trans hFs⟩) (P.card_fst hi.2.1),
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hFs⟩⟩

/-- The flag on another triangle of the tetrahedron at the point. -/
theorem mem_flagSet_of_sideTriangles {p : (Flag P)} {G : Finset V}
    (hG : G ∈ sideTriangles K p.1.1 p.1.2.2.1) : (p.1.1, G, p.1.2.2) ∈ (flagSet P) := by
  obtain ⟨hs, hi⟩ := flag_spec p
  obtain ⟨hG, hGs⟩ := Finset.mem_filter.1 hG
  exact mem_flagSet.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, hGs⟩,
    isIncidence_of_mem_trianglesAt hi.2.1 hG⟩

variable (P)

/-- Changing the end of the arc. -/
def flagEnd : Perm (Flag P) :=
  let g : (Flag P) → (Flag P) := fun p => ⟨(p.1.1, p.1.2.1, P.partner p.1.2.1 p.1.2.2),
    mem_flagSet.2 ⟨(flag_spec p).1, (flag_spec p).2.partner⟩⟩
  Function.Involutive.toPerm g fun p =>
    Subtype.ext (Prod.ext rfl (Prod.ext rfl (flag_spec p).2.partner_partner))

/-- Changing the triangle within the tetrahedron. -/
noncomputable def flagTriangle : Perm (Flag P) :=
  let g : (Flag P) → (Flag P) := fun p =>
    ⟨(p.1.1, swapIn (sideTriangles K p.1.1 p.1.2.2.1) p.1.2.1, p.1.2.2),
      mem_flagSet_of_sideTriangles (swapIn_mem (card_sideTriangles p).2)⟩
  Function.Involutive.toPerm g fun p => Subtype.ext (Prod.ext rfl (Prod.ext
    (swapIn_swapIn (card_sideTriangles p).1.le (card_sideTriangles p).2) rfl))

/-- Changing the tetrahedron. -/
noncomputable def flagTet (hK : K.IsPseudoManifold) : Perm (Flag P) :=
  let g : (Flag P) → (Flag P) := fun p => ⟨(swapIn (K.tetsAt p.1.2.1) p.1.1, p.1.2.1, p.1.2.2),
    mem_flagSet.2 ⟨swapIn_mem (flag_spec p).1, (flag_spec p).2⟩⟩
  Function.Involutive.toPerm g fun p => Subtype.ext (Prod.ext
    (swapIn_swapIn (hK.card_tetsAt_le _ (flag_spec p).2.1) (flag_spec p).1) rfl)

variable {P} (hK : K.IsPseudoManifold)

/-- Flags are equal when their three parts are. -/
theorem flag_ext {p q : (Flag P)} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2.1 = q.1.2.1)
    (h₃ : p.1.2.2 = q.1.2.2) : p = q :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- The flags are a surface with boundary. -/
theorem isBorderedSurface_flags :
    NormalSurfaces.Knottedness.IsBorderedSurface (flagEnd P) (flagTriangle P) (flagTet P hK) where
  invol₀ p := (flagEnd P).symm_apply_apply p
  invol₁ p := (flagTriangle P).symm_apply_apply p
  invol₂ p := (flagTet P hK).symm_apply_apply p
  ne₀ p e := (flag_spec p).2.partner_ne (congrArg (·.1.2.2) e)
  ne₁ p e := by
    obtain ⟨h2, hF⟩ := card_sideTriangles p
    obtain ⟨G, hG, hne⟩ := Finset.exists_mem_ne
      (s := sideTriangles K p.1.1 p.1.2.2.1) (by omega) p.1.2.1
    exact hne ((swapIn_eq h2.le hF hG hne).symm.trans (congrArg (·.1.2.1) e))
  comm _ := flag_ext rfl rfl rfl
  ne₀₂ p e := (flag_spec p).2.partner_ne (congrArg (·.1.2.2) e)

/-- Two flags in one tetrahedron at one point differ by the triangle. -/
theorem eq_or_eq_flagTriangle {p q : (Flag P)} (hs : q.1.1 = p.1.1) (hx : q.1.2.2 = p.1.2.2) :
    q = p ∨ q = (flagTriangle P) p := by
  by_cases hF : q.1.2.1 = p.1.2.1
  · exact Or.inl (flag_ext hs hF hx)
  · have hq := (card_sideTriangles q).2
    rw [hs, hx] at hq
    exact Or.inr (flag_ext hs
      (swapIn_eq (card_sideTriangles p).1.le (card_sideTriangles p).2 hq hF).symm hx)

/-- The flags at one point are one class. -/
theorem circleSetoid_of_point {p q : (Flag P)} (hx : q.1.2.2 = p.1.2.2) :
    circleSetoid (flagTriangle P) (flagTet P hK) p q := by
  classical
  set x := p.1.2.2 with hxdef
  let d : Finset V → ZMod 2 := fun u =>
    if ∃ r, circleSetoid (flagTriangle P) (flagTet P hK) p r ∧ r.1.1 = u ∧ r.1.2.2 = x then 1 else 0
  have hstep : ∀ {r r' : (Flag P)}, circleSetoid (flagTriangle P) (flagTet P hK) p r →
      r'.1.1 = r.1.1 → r'.1.2.2 = r.1.2.2 →
      circleSetoid (flagTriangle P) (flagTet P hK) p r' := by
    intro r r' hr h₁ h₂
    rcases eq_or_eq_flagTriangle h₁ h₂ with rfl | rfl
    · exact hr
    · exact Setoid.trans' _ hr (circleSetoid_left _ _ _)
  have hs : ∀ r : (Flag P), r.1.2.2 = x → r.1.1 ∈ K.tetsAt x.1 := fun r hr => by
    obtain ⟨hs, hi⟩ := flag_spec r
    obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hs, hr ▸ hi.2.2.trans hFs⟩
  have hd := hK.star_connected x.1 (P.mem_edges x (flag_spec p).2.2.1) d
    (fun F hF s hsF t htF => ?_) _ (hs p rfl) _ (hs q hx)
  · have h1 : d p.1.1 = 1 := if_pos ⟨p, Setoid.refl' _ _, rfl, rfl⟩
    rw [h1] at hd
    simp only [d] at hd
    split at hd
    · next h =>
      obtain ⟨r, hr, e₁, e₂⟩ := h
      exact hstep hr e₁.symm (hx.trans e₂.symm)
    · exact absurd hd one_ne_zero
  by_cases hst : s = t
  · rw [hst]
  have hi : P.IsIncidence F x := isIncidence_of_mem_trianglesAt (flag_spec p).2.2.1 hF
  let a : (Flag P) := ⟨(s, F, x), mem_flagSet.2 ⟨hsF, hi⟩⟩
  let b : (Flag P) := ⟨(t, F, x), mem_flagSet.2 ⟨htF, hi⟩⟩
  have hab : (flagTet P hK) a = b := flag_ext
    (swapIn_eq (hK.card_tetsAt_le F (Finset.mem_filter.1 hF).1) hsF htF (Ne.symm hst)) rfl rfl
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨r, hr, e₁, e₂⟩
  · exact ⟨b, hab ▸ Setoid.trans' _ (hstep (r' := a) hr e₁.symm e₂.symm)
      (circleSetoid_right _ _ a), rfl, rfl⟩
  · refine ⟨a, Setoid.trans' _ (hstep (r' := b) hr e₁.symm e₂.symm) ?_, rfl, rfl⟩
    exact hab ▸ Setoid.symm' _ (circleSetoid_right _ _ a)

/-- Classes counted by a surjective map with the classes as fibres. -/
private theorem card_classes {X Y : Type*} (s : Setoid X) (f : X → Y) (hf : Function.Surjective f)
    (hs : s ≤ Setoid.ker f) (hs' : ∀ a b, f a = f b → s a b) :
    Nat.card (Quotient s) = Nat.card Y := by
  have e : s = Setoid.ker f := le_antisymm hs fun a b h => hs' a b h
  exact e ▸ Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)

/-- A connected pattern has a connected surface. -/
theorem isConnected_flags (hc : P.IsConnected) :
    FlagSurface.IsConnected (flagEnd P) (flagTriangle P) (flagTet P hK) := by
  classical
  intro p q
  let R := FlagSurface.flagSetoid (flagEnd P) (flagTriangle P) (flagTet P hK)
  have hpoint : ∀ {a b : (Flag P)}, b.1.2.2 = a.1.2.2 → R a b := fun hx =>
    (le_sup_right : circleSetoid (flagTriangle P) (flagTet P hK) ≤ R) (circleSetoid_of_point hK hx)
  let f : Finset V × ℤ → ZMod 2 := fun z => if ∃ r, R p r ∧ r.1.2.2 = z then 1 else 0
  have hf : ∀ F z, P.IsIncidence F z → f (P.partner F z) = f z := by
    intro F z hi
    obtain ⟨s, hs⟩ := tetsAt_nonempty hi.1
    let a : (Flag P) := ⟨(s, F, z), mem_flagSet.2 ⟨hs, hi⟩⟩
    have hab := FlagSurface.flagSetoid_apply₀ (flagEnd P) (flagTriangle P) (flagTet P hK) a
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨r, hr, e⟩
    · exact ⟨a, Setoid.trans' _ (Setoid.trans' _ hr (hpoint e.symm)) (Setoid.symm' _ hab), rfl⟩
    · exact ⟨(flagEnd P) a, Setoid.trans' _ (Setoid.trans' _ hr (hpoint e.symm)) hab, rfl⟩
  have h := hc.2 f hf _ (flag_spec p).2.2.1 _ (flag_spec q).2.2.1
  have h1 : f p.1.2.2 = 1 := if_pos ⟨p, Setoid.refl' _ _, rfl⟩
  rw [h1] at h
  simp only [f] at h
  split at h
  · next h' =>
    obtain ⟨r, hr, e⟩ := h'
    exact Setoid.trans' _ hr (hpoint e.symm)
  · exact absurd h one_ne_zero

/-- The classes of the points are the points. -/
theorem numCircles_flagTriangle_flagTet :
    numCircles (flagTriangle P) (flagTet P hK) = P.pts.card := by
  classical
  refine (card_classes (circleSetoid (flagTriangle P) (flagTet P hK))
    (fun p : (Flag P) => (⟨p.1.2.2, (flag_spec p).2.2.1⟩ : P.pts)) ?_
    (circleSetoid_le (fun _ => rfl) fun _ => rfl) fun a b e =>
      circleSetoid_of_point hK (congrArg Subtype.val e).symm).trans
    (Nat.card_eq_finsetCard _)
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, hxs, -⟩ := K.mem_edges.1 (P.mem_edges x hx)
  obtain ⟨F, G, -, hF, hFs, -⟩ := exists_two_trianglesAt hs hxs (P.card_fst hx)
  exact ⟨⟨(s, F, x), mem_flagSet.2 ⟨Finset.mem_filter.2 ⟨hs, hFs⟩,
    isIncidence_of_mem_trianglesAt hx hF⟩⟩, rfl⟩

/-- The classes of the sides are the arcs. -/
theorem numCircles_flagEnd_flagTet :
    numCircles (flagEnd P) (flagTet P hK) = P.arcs.card := by
  classical
  let f : (Flag P) → P.arcs := fun p => if h : p.1.2 ∈ P.arcs then ⟨p.1.2, h⟩ else
    ⟨(p.1.2.1, P.partner p.1.2.1 p.1.2.2), (mem_arcs_partner_iff (flag_spec p).2).2 h⟩
  have hval : ∀ p, (f p).1.1 = p.1.2.1 ∧
      ((f p).1.2 = p.1.2.2 ∨ (f p).1.2 = P.partner p.1.2.1 p.1.2.2) := fun p => by
    simp only [f]
    split
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  refine (card_classes (circleSetoid (flagEnd P) (flagTet P hK)) f ?_
    (circleSetoid_le (fun p => ?_) fun p => ?_) fun a b e => ?_).trans
    (Nat.card_eq_finsetCard _)
  · rintro ⟨⟨F, x⟩, hq⟩
    have hi := mem_incidences.1 (Finset.mem_filter.1 hq).1
    obtain ⟨s, hs⟩ := tetsAt_nonempty hi.1
    exact ⟨⟨(s, F, x), mem_flagSet.2 ⟨hs, hi⟩⟩, dif_pos hq⟩
  · have hi := (flag_spec p).2
    have hiff := mem_arcs_partner_iff hi
    show f p = f (flagEnd P p)
    by_cases hp : p.1.2 ∈ P.arcs
    · have hn : (flagEnd P p).1.2 ∉ P.arcs := fun h => hiff.1 h hp
      simp only [f, dif_pos hp, dif_neg hn]
      exact Subtype.ext (Prod.ext rfl hi.partner_partner.symm)
    · have hq : (flagEnd P p).1.2 ∈ P.arcs := hiff.2 hp
      simp only [f, dif_neg hp, dif_pos hq]
      rfl
  · exact rfl
  · have hF : b.1.2.1 = a.1.2.1 := by rw [← (hval b).1, ← (hval a).1, e]
    have hz : b.1.2.2 = a.1.2.2 ∨ b.1.2.2 = P.partner a.1.2.1 a.1.2.2 := by
      have hb := (hval b).2
      rw [← e, hF] at hb
      have hi := (flag_spec a).2
      have hib : P.IsIncidence a.1.2.1 b.1.2.2 := hF ▸ (flag_spec b).2
      rcases (hval a).2 with ea | ea <;> rw [ea] at hb <;> rcases hb with eb | eb
      · exact Or.inl eb.symm
      · exact Or.inr (by rw [eb, hib.partner_partner])
      · exact Or.inr eb.symm
      · exact Or.inl (by
          rw [← hib.partner_partner, ← eb, hi.partner_partner])
    have htet : ∀ {c : (Flag P)}, b.1.2 = c.1.2 →
        circleSetoid (flagEnd P) (flagTet P hK) c b := by
      intro c hc
      by_cases hs : b.1.1 = c.1.1
      · rw [show b = c from Subtype.ext (Prod.ext hs hc)]
      · have hm : b.1.1 ∈ K.tetsAt c.1.2.1 := congrArg Prod.fst hc ▸ (flag_spec b).1
        have : (flagTet P hK) c = b := Subtype.ext (Prod.ext
          (swapIn_eq (hK.card_tetsAt_le _ (flag_spec c).2.1) (flag_spec c).1 hm hs) hc.symm)
        exact this ▸ circleSetoid_right _ _ c
    rcases hz with hz | hz
    · exact htet (Prod.ext hF hz)
    · exact Setoid.trans' _ (circleSetoid_left _ _ a) (htet (c := (flagEnd P) a) (Prod.ext hF hz))

omit hK in
/-- The classes of the polygons are the curves. -/
theorem numCircles_flagEnd_flagTriangle :
    (numCircles (flagEnd P) (flagTriangle P) : ℤ) = ∑ s ∈ K.tets, ((P.curvesIn s).card : ℤ) := by
  classical
  rw [← Nat.cast_sum, ← Finset.card_sigma, Nat.cast_inj]
  have hmem : ∀ p : (Flag P), p.1.1 ∈ K.tets ∧ p.1.2.2 ∈ P.ptsIn p.1.1 := fun p => by
    obtain ⟨hs, hi⟩ := flag_spec p
    obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
    exact ⟨hs, Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩⟩
  let f : (Flag P) → (K.tets.sigma P.curvesIn : Finset _) := fun p =>
    ⟨⟨p.1.1, P.curve (hmem p).1 ⟨_, (hmem p).2⟩⟩,
      Finset.mem_sigma.2 ⟨(hmem p).1, (mem_curvesIn (hmem p).1).2 ⟨_, rfl⟩⟩⟩
  refine (card_classes (circleSetoid (flagEnd P) (flagTriangle P)) f ?_
    (circleSetoid_le (fun p => ?_) fun p => rfl) fun a b e => ?_).trans
    (Nat.card_eq_finsetCard _)
  · rintro ⟨⟨s, C⟩, hq⟩
    obtain ⟨hs, hC⟩ : s ∈ K.tets ∧ C ∈ P.curvesIn s := Finset.mem_sigma.1 hq
    obtain ⟨z, rfl⟩ := (mem_curvesIn hs).1 hC
    obtain ⟨hzp, hzs⟩ := Finset.mem_filter.1 z.2
    obtain ⟨F, G, -, hF, hFs, -⟩ := exists_two_trianglesAt hs hzs (P.card_fst hzp)
    exact ⟨⟨(s, F, z.1), mem_flagSet.2 ⟨Finset.mem_filter.2 ⟨hs, hFs⟩,
      isIncidence_of_mem_trianglesAt hzp hF⟩⟩, rfl⟩
  · obtain ⟨hs, hi⟩ := flag_spec p
    have hy : P.partner p.1.2.1 p.1.2.2 ∈ P.curve (hmem p).1 ⟨_, (hmem p).2⟩ :=
      (isClosedIn_curve _ _).partner_mem _ (self_mem_curve _ _) _
        (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) (Finset.mem_filter.1 hs).2
    obtain ⟨_, ey⟩ := curve_eq_of_mem _ hy
    exact Subtype.ext (congrArg (Sigma.mk p.1.1) ey.symm)
  · obtain ⟨hsa, ec⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val e)
    have hcl : P.IsClosedIn a.1.1 {z ∈ P.ptsIn a.1.1 |
        ∃ r, circleSetoid (flagEnd P) (flagTriangle P) a r ∧ r.1.1 = a.1.1 ∧ r.1.2.2 = z} := by
      refine ⟨fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1,
        fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2, fun z hz G hG hGs => ?_⟩
      obtain ⟨hz, r, hr, e₁, e₂⟩ := Finset.mem_filter.1 hz
      let c : (Flag P) := ⟨(a.1.1, G, z), mem_flagSet.2 ⟨Finset.mem_filter.2 ⟨(hmem a).1, hGs⟩,
        isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hz).1 hG⟩⟩
      have hrc : circleSetoid (flagEnd P) (flagTriangle P) a c := by
        rcases eq_or_eq_flagTriangle (p := r) (q := c) e₁.symm e₂.symm with h | h
        · exact h ▸ hr
        · exact h ▸ Setoid.trans' _ hr (circleSetoid_right _ _ _)
      refine Finset.mem_filter.2 ⟨?_, (flagEnd P) c,
        Setoid.trans' _ hrc (circleSetoid_left _ _ c), rfl, rfl⟩
      exact (hmem (flagEnd P c)).2
    have hsub := hcl.curve_subset (hmem a).1 (x := ⟨_, (hmem a).2⟩)
      (Finset.mem_filter.2 ⟨(hmem a).2, a, Setoid.refl' _ _, rfl, rfl⟩)
    have hb : b.1.2.2 ∈ P.curve (hmem a).1 ⟨_, (hmem a).2⟩ := by
      rw [show P.curve (hmem a).1 ⟨_, (hmem a).2⟩ = P.curve (hmem b).1 ⟨_, (hmem b).2⟩ from
        eq_of_heq ec]
      exact self_mem_curve _ _
    obtain ⟨-, r, hr, e₁, e₂⟩ := Finset.mem_filter.1 (hsub hb)
    rcases eq_or_eq_flagTriangle (p := r) (q := b) (hsa.symm.trans e₁.symm) e₂.symm with h | h
    · exact h ▸ hr
    · exact h ▸ Setoid.trans' _ hr (circleSetoid_right _ _ _)

/-- **The two Euler characteristics agree.** -/
theorem eulerChar_flags :
    FlagSurface.eulerChar (flagEnd P) (flagTriangle P) (flagTet P hK) = P.eulerChar := by
  rw [FlagSurface.eulerChar, numCircles_flagTriangle_flagTet, numCircles_flagEnd_flagTet,
    numCircles_flagEnd_flagTriangle, eulerChar]

/-- **Values on the flags of an acyclic connected pattern with boundary come from values at its
points**, if their quotients along each arc agree from all tetrahedra at it. -/
theorem exists_pointPotential (hK : K.IsPseudoManifold) (hP : P.IsAcyclic) (hc : P.IsConnected)
    (hb : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1) {G : Type*} [Group G]
    (ψ : Finset V → Finset V → G)
    (hψ : ∀ F x, P.IsIncidence F x → ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F,
      (ψ t x.1)⁻¹ * ψ t (P.partner F x).1 = (ψ s x.1)⁻¹ * ψ s (P.partner F x).1) :
    ∃ φ : Finset V × ℤ → G, ∀ F x, P.IsIncidence F x → ∀ s ∈ K.tetsAt F,
      (φ x)⁻¹ * φ (P.partner F x) = (ψ s x.1)⁻¹ * ψ s (P.partner F x).1 := by
  classical
  obtain ⟨F, x, hi, h1⟩ := hb
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
  have hs' : s ∈ K.tetsAt F := hs ▸ Finset.mem_singleton_self s
  obtain ⟨φ, hφ₁, hφ₂, hφ⟩ := (isBorderedSurface_flags hK).exists_potential
    (isConnected_flags hK hc)
    ((eulerChar_flags hK).trans ((hc.isAcyclic_iff_eulerChar_eq_one hK ⟨F, x, hi, h1⟩).1 hP))
    ⟨⟨(s, F, x), mem_flagSet.2 ⟨hs', hi⟩⟩, flag_ext (by
      show swapIn (K.tetsAt F) s = s
      simpa [hs] using swapIn_mem hs') rfl rfl⟩
    (ψ := fun p => ψ p.1.1 p.1.2.2.1) (fun _ => rfl)
    fun p => hψ _ _ (flag_spec p).2 _ (flag_spec p).1 _ (swapIn_mem (flag_spec p).1)
  have hconst : ∀ {p q : (Flag P)}, q.1.2.2 = p.1.2.2 → φ q = φ p := fun hx =>
    ((circleSetoid_le (r := Setoid.ker φ) (fun r => (hφ₁ r).symm) fun r => (hφ₂ r).symm)
      (circleSetoid_of_point hK hx)).symm
  let Φ : Finset V × ℤ → G := fun z =>
    if h : ∃ p : (Flag P), p.1.2.2 = z then φ h.choose else 1
  have hΦ : ∀ p : (Flag P), Φ p.1.2.2 = φ p := fun p => by
    have h : ∃ q : (Flag P), q.1.2.2 = p.1.2.2 := ⟨p, rfl⟩
    simp only [Φ, dif_pos h]
    exact hconst h.choose_spec
  refine ⟨Φ, fun F x hi s hs => ?_⟩
  let p : (Flag P) := ⟨(s, F, x), mem_flagSet.2 ⟨hs, hi⟩⟩
  rw [show Φ x = φ p from hΦ p, show Φ (P.partner F x) = φ (flagEnd P p) from hΦ (flagEnd P p)]
  exact hφ p

end NormalSurfaces.Knottedness
