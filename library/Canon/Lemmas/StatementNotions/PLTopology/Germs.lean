/-
Germs of piecewise-linear sets.
-/
import Canon.Lemmas.StatementNotions.PLManifold.Boundary
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Germs of piecewise-linear sets

Isomorphisms between the germs of two subsets of normed spaces at points.

## Main definitions

* `PLTopology.IsGermIso f g P x Q y`: the maps `f` and `g` are inverse isomorphisms between the germ
  of `P` at `x` and the germ of `Q` at `y`.
* `PLTopology.SameGerm P x Q y`: the germs are isomorphic.

## Main results

* `PLTopology.sameGerm_iff`: isomorphic germs are homeomorphic neighbourhoods.
* `PLTopology.isLocallyCube_of_sameGerm`, `PLTopology.mem_boundarySet_iff_of_sameGerm`: being a
  manifold and being a boundary point are properties of the germ.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- A composite of maps which are piecewise linear near the points is piecewise linear near the
first one. -/
theorem exists_isPLOn_comp {f : E → F} {f' : F → G} {P : Set E} {x : E} {Q : Set F}
    {y : F} (ht : Tendsto f (𝓝[P] x) (𝓝[Q] y)) (hf : ∃ U ∈ 𝓝[P] x, IsPLOn f U)
    (hf' : ∃ V ∈ 𝓝[Q] y, IsPLOn f' V) :
    ∃ U ∈ 𝓝[P] x, IsPLOn (f' ∘ f) U := by
  obtain ⟨U, hU, hf⟩ := hf
  obtain ⟨V, hV, hf'⟩ := hf'
  exact ⟨U ∩ f ⁻¹' V, inter_mem hU (ht hV), hf'.comp (hf.mono inter_subset_left) fun z hz => hz.2⟩

/-- The product of two piecewise-affine maps is piecewise linear. -/
theorem IsPLOn.prodMap {f : E → F} {f' : G → H} {U : Set E} {U' : Set G}
    (hf : IsPLOn f U) (hf' : IsPLOn f' U') :
    IsPLOn (Prod.map f f') (U ×ˢ U') :=
  (hf.comp (isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ E G).toContinuousAffineMap _) fun _ h => h.1).prodMk
  (hf'.comp (isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ E G).toContinuousAffineMap _) fun _ h => h.2)

/-- The map `f` carries the set `P` near its point `x` onto the set `Q` near its point `y`, the map
`g` carries `Q` near `y` onto `P` near `x`, they are inverse to each other there, and both are
piecewise linear there. -/
structure IsGermIso (f : E → F) (g : F → E) (P : Set E) (x : E) (Q : Set F) (y : F) : Prop where
  /-- The point lies in its set. -/
  mem : x ∈ P
  /-- The point goes to the point. -/
  apply_eq : f x = y
  /-- The map is piecewise linear near the point. -/
  left_affine : ∃ U ∈ 𝓝[P] x, IsPLOn f U
  /-- The inverse is piecewise linear near the point. -/
  right_affine : ∃ V ∈ 𝓝[Q] y, IsPLOn g V
  /-- The inverse undoes the map. -/
  left_inv : ∀ᶠ z in 𝓝[P] x, f z ∈ Q ∧ g (f z) = z
  /-- The map undoes the inverse. -/
  right_inv : ∀ᶠ w in 𝓝[Q] y, g w ∈ P ∧ f (g w) = w

namespace IsGermIso

variable {f : E → F} {g : F → E} {P : Set E} {x : E} {Q : Set F} {y : F}

/-- The second point lies in the second set. -/
theorem mem_right (h : IsGermIso f g P x Q y) : y ∈ Q :=
  h.apply_eq ▸ (h.left_inv.self_of_nhdsWithin h.mem).1

/-- The inverse carries the point back. -/
theorem apply_eq_right (h : IsGermIso f g P x Q y) : g y = x :=
  h.apply_eq ▸ (h.left_inv.self_of_nhdsWithin h.mem).2

/-- The inverse of an isomorphism of germs is one. -/
theorem symm (h : IsGermIso f g P x Q y) : IsGermIso g f Q y P x :=
  ⟨h.mem_right, h.apply_eq_right, h.right_affine, h.left_affine, h.right_inv, h.left_inv⟩

/-- An isomorphism of germs carries neighbourhoods to neighbourhoods. -/
theorem tendsto (h : IsGermIso f g P x Q y) : Tendsto f (𝓝[P] x) (𝓝[Q] y) := by
  obtain ⟨U, hU, hf⟩ := h.left_affine
  refine tendsto_nhdsWithin_iff.2 ⟨?_, h.left_inv.mono fun z hz => hz.1⟩
  have := (hf.1 x (mem_of_mem_nhdsWithin h.mem hU)).tendsto
  rw [h.apply_eq] at this
  exact this.mono_left (nhdsWithin_le_of_mem hU)

/-- Isomorphisms of germs compose. -/
theorem trans {f' : F → G} {g' : G → F} {R : Set G} {z : G} (h : IsGermIso f g P x Q y)
    (h' : IsGermIso f' g' Q y R z) : IsGermIso (f' ∘ f) (g ∘ g') P x R z := by
  refine ⟨h.mem, (congrArg f' h.apply_eq).trans h'.apply_eq,
    exists_isPLOn_comp h.tendsto h.left_affine h'.left_affine,
    exists_isPLOn_comp h'.symm.tendsto h'.right_affine h.right_affine, ?_, ?_⟩
  · filter_upwards [h.left_inv, h.tendsto.eventually h'.left_inv] with w hw hw'
    exact ⟨hw'.1, (congrArg g hw'.2).trans hw.2⟩
  · filter_upwards [h'.right_inv, h'.symm.tendsto.eventually h.right_inv] with w hw hw'
    exact ⟨hw'.1, (congrArg f' hw'.2).trans hw.2⟩

/-- Only the sets near the points matter. -/
theorem congr_set {P' : Set E} {Q' : Set F} (h : IsGermIso f g P x Q y)
    (hP : ∀ᶠ z in 𝓝 x, z ∈ P' ↔ z ∈ P) (hQ : ∀ᶠ w in 𝓝 y, w ∈ Q' ↔ w ∈ Q) :
    IsGermIso f g P' x Q' y := by
  have hP' : 𝓝[P'] x = 𝓝[P] x := nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 hP)
  have hQ' : 𝓝[Q'] y = 𝓝[Q] y := nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 hQ)
  refine ⟨hP.self_of_nhds.2 h.mem, h.apply_eq, hP' ▸ h.left_affine, hQ' ▸ h.right_affine, ?_, ?_⟩
  · rw [hP']
    filter_upwards [h.left_inv, h.tendsto.mono_right nhdsWithin_le_nhds |>.eventually hQ]
      with z hz hz'
    exact ⟨hz'.2 hz.1, hz.2⟩
  · rw [hQ']
    filter_upwards [h.right_inv, h.symm.tendsto.mono_right nhdsWithin_le_nhds |>.eventually hP]
      with w hw hw'
    exact ⟨hw'.2 hw.1, hw.2⟩

/-- Maps which are piecewise linear near the points and inverse to each other. -/
theorem of_affine (hx : x ∈ P) (hxy : f x = y) (hf : ∃ U ∈ 𝓝 x, IsPLOn f U)
    (hg : ∃ V ∈ 𝓝 y, IsPLOn g V) (hl : ∀ᶠ z in 𝓝 x, z ∈ P → f z ∈ Q ∧ g (f z) = z)
    (hr : ∀ᶠ w in 𝓝 y, w ∈ Q → g w ∈ P ∧ f (g w) = w) : IsGermIso f g P x Q y :=
  ⟨hx, hxy, hf.imp fun _ h => ⟨nhdsWithin_le_nhds h.1, h.2⟩,
    hg.imp fun _ h => ⟨nhdsWithin_le_nhds h.1, h.2⟩, eventually_nhdsWithin_iff.2 hl,
    eventually_nhdsWithin_iff.2 hr⟩

/-- Every germ is isomorphic to itself. -/
theorem refl {P : Set E} {x : E} (hx : x ∈ P) : IsGermIso id id P x P x :=
  .of_affine hx rfl
    ⟨univ, univ_mem, isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _⟩
    ⟨univ, univ_mem, isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _⟩
    (.of_forall fun _ h => ⟨h, rfl⟩) (.of_forall fun _ h => ⟨h, rfl⟩)

/-- The product of two isomorphisms of germs. -/
theorem prodMap {f' : G → H} {g' : H → G} {P' : Set G} {x' : G} {Q' : Set H} {y' : H}
    (h : IsGermIso f g P x Q y) (h' : IsGermIso f' g' P' x' Q' y') :
    IsGermIso (Prod.map f f') (Prod.map g g') (P ×ˢ P') (x, x') (Q ×ˢ Q') (y, y') := by
  obtain ⟨U, hU, hf⟩ := h.left_affine
  obtain ⟨U', hU', hf'⟩ := h'.left_affine
  obtain ⟨V, hV, hg⟩ := h.right_affine
  obtain ⟨V', hV', hg'⟩ := h'.right_affine
  refine ⟨⟨h.mem, h'.mem⟩, Prod.ext h.apply_eq h'.apply_eq,
    ⟨U ×ˢ U', ?_, IsPLOn.prodMap hf hf'⟩,
    ⟨V ×ˢ V', ?_, IsPLOn.prodMap hg hg'⟩, ?_, ?_⟩
  all_goals rw [nhdsWithin_prod_eq]
  · exact prod_mem_prod hU hU'
  · exact prod_mem_prod hV hV'
  · filter_upwards [h.left_inv.prod_mk h'.left_inv] with z hz
    exact ⟨⟨hz.1.1, hz.2.1⟩, Prod.ext hz.1.2 hz.2.2⟩
  · filter_upwards [h.right_inv.prod_mk h'.right_inv] with z hz
    exact ⟨⟨hz.1.1, hz.2.1⟩, Prod.ext hz.1.2 hz.2.2⟩

end IsGermIso

/-- An isomorphism of germs restricts to corresponding subsets. -/
theorem IsGermIso.inter {f : E → F} {g : F → E} {P P' : Set E} {x : E} {Q Q' : Set F} {y : F}
    (h : IsGermIso f g P x Q y) (hx : x ∈ P') (hPQ : ∀ᶠ z in 𝓝[P] x, z ∈ P' ↔ f z ∈ Q') :
    IsGermIso f g (P ∩ P') x (Q ∩ Q') y := by
  have hP : 𝓝[P ∩ P'] x ≤ 𝓝[P] x := nhdsWithin_mono x inter_subset_left
  have hQ : 𝓝[Q ∩ Q'] y ≤ 𝓝[Q] y := nhdsWithin_mono y inter_subset_left
  refine ⟨⟨h.mem, hx⟩, h.apply_eq, h.left_affine.imp fun U hU => ⟨hP hU.1, hU.2⟩,
    h.right_affine.imp fun U hU => ⟨hQ hU.1, hU.2⟩, ?_, ?_⟩
  · filter_upwards [hP h.left_inv, hP hPQ, self_mem_nhdsWithin] with z hz hz' hzP
    exact ⟨⟨hz.1, hz'.1 hzP.2⟩, hz.2⟩
  · filter_upwards [hQ h.right_inv, hQ (h.symm.tendsto.eventually hPQ), self_mem_nhdsWithin]
      with w hw hw' hwQ
    exact ⟨⟨hw.1, hw'.2 (hw.2.symm ▸ hwQ.2)⟩, hw.2⟩

/-- The set `P` near `x` is carried piecewise linearly onto the set `Q` near `y`, with such an
inverse. -/
def SameGerm (P : Set E) (x : E) (Q : Set F) (y : F) : Prop :=
  ∃ f g, IsGermIso f g P x Q y

/-- Isomorphic germs, the other way round. -/
theorem SameGerm.symm {P : Set E} {x : E} {Q : Set F} {y : F} (h : SameGerm P x Q y) :
    SameGerm Q y P x :=
  let ⟨f, g, h⟩ := h
  ⟨g, f, h.symm⟩

/-- Isomorphy of germs is transitive. -/
theorem SameGerm.trans {P : Set E} {x : E} {Q : Set F} {y : F} {R : Set G} {z : G}
    (h : SameGerm P x Q y) (h' : SameGerm Q y R z) : SameGerm P x R z :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ⟨_, _, h.trans h'⟩

/-- Sets which are equal near a point have the same germ. -/
theorem sameGerm_of_eventually {P Q : Set E} {x : E} (hx : x ∈ P)
    (h : ∀ᶠ z in 𝓝 x, z ∈ Q ↔ z ∈ P) : SameGerm P x Q x :=
  ⟨id, id, (IsGermIso.refl hx).congr_set (.of_forall fun _ => Iff.rfl) h⟩

section Manifold

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Two sets have isomorphic germs if and only if neighbourhoods of the points in them are piecewise
linearly homeomorphic. -/
theorem sameGerm_iff {P : Set V} {x : V} {Q : Set W} {y : W} :
    SameGerm P x Q y ↔ ∃ B ⊆ P, ∃ C ⊆ Q, B ∈ 𝓝[P] x ∧ C ∈ 𝓝[Q] y ∧
      ∃ (e : PLHomeo B C) (hx : x ∈ B), (e ⟨x, hx⟩ : W) = y := by
  constructor
  · rintro ⟨f, g, h⟩
    obtain ⟨U, hU, hf⟩ := h.left_affine
    obtain ⟨U', hU', hg⟩ := h.right_affine
    let B : Set V := {z | (z ∈ P ∧ z ∈ U) ∧ (f z ∈ Q ∧ f z ∈ U') ∧ g (f z) = z}
    let C : Set W := {w | (w ∈ Q ∧ w ∈ U') ∧ (g w ∈ P ∧ g w ∈ U) ∧ f (g w) = w}
    have hBC : ∀ z ∈ B, f z ∈ C := fun z hz => ⟨hz.2.1, hz.2.2.symm ▸ hz.1, by rw [hz.2.2]⟩
    have hCB : ∀ w ∈ C, g w ∈ B := fun w hw => ⟨hw.2.1, hw.2.2.symm ▸ hw.1, by rw [hw.2.2]⟩
    have hfB : IsPL fun z : B => (⟨f z, hBC z z.2⟩ : C) :=
      (isPL_iff_isPLOn (f' := f) fun _ => rfl).2 fun _ _ =>
        ⟨B, self_mem_nhdsWithin, hf.mono fun z hz => hz.1.2⟩
    have hgC : IsPL fun w : C => (⟨g w, hCB w w.2⟩ : B) :=
      (isPL_iff_isPLOn (f' := g) fun _ => rfl).2 fun _ _ =>
        ⟨C, self_mem_nhdsWithin, hg.mono fun w hw => hw.1.2⟩
    have hB : B ∈ 𝓝[P] x := by
      filter_upwards [self_mem_nhdsWithin, hU, h.left_inv, h.tendsto hU'] with z h1 h2 h3 h4
      exact ⟨⟨h1, h2⟩, ⟨h3.1, h4⟩, h3.2⟩
    have hC : C ∈ 𝓝[Q] y := by
      filter_upwards [self_mem_nhdsWithin, hU', h.right_inv, h.symm.tendsto hU] with w h1 h2 h3 h4
      exact ⟨⟨h1, h2⟩, ⟨h3.1, h4⟩, h3.2⟩
    exact ⟨B, fun z hz => hz.1.1, C, fun w hw => hw.1.1, hB, hC,
      { toFun := fun z => ⟨f z, hBC z z.2⟩
        invFun := fun w => ⟨g w, hCB w w.2⟩
        left_inv := fun z => Subtype.ext z.2.2.2
        right_inv := fun w => Subtype.ext w.2.2.2
        continuous_toFun := hfB.continuous
        continuous_invFun := hgC.continuous
        isPL_toFun := hfB
        isPL_invFun := hgC }, mem_of_mem_nhdsWithin h.mem hB, h.apply_eq⟩
  · rintro ⟨B, hBP, C, hCQ, hB, hC, e, hx, rfl⟩
    obtain ⟨F, hF⟩ := exists_extension e
    obtain ⟨G, hG⟩ := exists_extension e.symm
    have hGF : ∀ z : B, G (F z) = z := fun z => by rw [hF, hG, e.symm_apply_apply]
    have hFG : ∀ w : C, F (G w) = w := fun w => by rw [hG, hF, e.apply_symm_apply]
    refine ⟨F, G, hBP hx, hF ⟨x, hx⟩,
      nhdsWithin_eq_of_subset hBP hB ▸ (isPL_iff_isPLOn hF).1 e.isPL x hx,
      nhdsWithin_eq_of_subset hCQ hC ▸ (isPL_iff_isPLOn hG).1 e.symm.isPL _ (e ⟨x, hx⟩).2, ?_, ?_⟩
    · filter_upwards [hB] with z hz
      exact ⟨hF ⟨z, hz⟩ ▸ hCQ (e ⟨z, hz⟩).2, hGF ⟨z, hz⟩⟩
    · filter_upwards [hC] with w hw
      exact ⟨hG ⟨w, hw⟩ ▸ hBP (e.symm ⟨w, hw⟩).2, hFG ⟨w, hw⟩⟩

/-- Being locally a cube is a property of the germ. -/
theorem isLocallyCube_of_sameGerm {k : ℕ} {P : Set V} {x : V} {Q : Set W} {y : W}
    (h : SameGerm P x Q y) (hQ : IsLocallyCube k Q y) : IsLocallyCube k P x := by
  obtain ⟨B, hBP, C, hCQ, hB, hC, e, hx, rfl⟩ := sameGerm_iff.1 h
  exact hQ.of_germ hBP hB e hx hCQ hC

/-- Being a boundary point is a property of the germ. -/
theorem mem_boundarySet_iff_of_sameGerm {k : ℕ} [NeZero k] {P : Set V} {x : V} {Q : Set W} {y : W}
    (h : SameGerm P x Q y) : x ∈ boundarySet k P ↔ y ∈ boundarySet k Q := by
  obtain ⟨B, hBP, C, hCQ, hB, hC, e, hx, rfl⟩ := sameGerm_iff.1 h
  exact mem_boundarySet_iff_of_germ hBP hCQ e.toHomeomorph ⟨x, hx⟩ hB hC

/-- A set that is locally a cube has there the germ of the orthant at one of its points. -/
theorem exists_sameGerm_orthant {k : ℕ} {P : Set V} {x : V} (h : IsLocallyCube k P x) (hx : x ∈ P) :
    ∃ y, SameGerm P x (orthant k) y := by
  obtain ⟨B, hBP, hB, ⟨e⟩⟩ := h
  have hxB := mem_of_mem_nhdsWithin hx hB
  obtain ⟨r, hr⟩ := exists_cube_mem_nhdsWithin_orthant (e ⟨x, hxB⟩)
  exact ⟨_, sameGerm_iff.2 ⟨B, hBP, cube k, fun z hz => hz.1, hB, hr, e.trans r, hxB, rfl⟩⟩

end Manifold

end PLTopology
