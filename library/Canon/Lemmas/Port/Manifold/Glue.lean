import Canon.Lemmas.Port.Manifold.Descent
import Canon.Lemmas.Port.Manifold.HalfLine
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Gluing manifolds with boundary along collars

Two manifolds `W₁`, `W₂` modelled on `J.prod (𝓡∂ 1)` with collars `Y × [0, ∞)` of closed pieces
of their boundaries are glued along the zero sections. The glued space `G.Space` is the quotient
of `W₁ ⊕ W₂`. Its smooth structure is the one for which the two complements of the zero sections
and the seam `Y × ℝ` (positive numbers in the second collar, negative ones in the first) are
open submanifolds.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology

noncomputable section

namespace Port.Manifold

/-- A map that restricts to an open embedding along open embeddings covering its source is a
local homeomorphism at the covered points. -/
private theorem exists_openPartialHomeomorph {A M X : Type*} [TopologicalSpace A]
    [TopologicalSpace M] [TopologicalSpace X] {f : M → X} {ι : A → M} {g : A → X}
    (hι : Topology.IsOpenEmbedding ι) (hg : Topology.IsOpenEmbedding g) (h : f ∘ ι = g) (a : A) :
    ∃ e : OpenPartialHomeomorph M X, ι a ∈ e.source ∧ f = e := by
  have h₁ : IsLocalHomeomorphOn (f ∘ ι) univ := (h ▸ hg).isLocalHomeomorph.isLocalHomeomorphOn
  exact h₁.of_comp_right hι.isLocalHomeomorph.isLocalHomeomorphOn (ι a) ⟨a, mem_univ a, rfl⟩

/-- Negation is a local diffeomorphism of the line. -/
private theorem isLocalDiffeomorphAt_neg (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ -x) t :=
  (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph t

/-- Two points with different images under an open embedding of a Hausdorff space have disjoint
neighbourhoods. -/
private theorem separatedNhds_of_isOpenEmbedding {A X : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace X] {e : A → X} (he : Topology.IsOpenEmbedding e) (a b : A)
    (h : e a ≠ e b) : SeparatedNhds {e a} {e b} := by
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation (ne_of_apply_ne e h)
  exact ⟨e '' U, e '' V, he.isOpenMap U hU, he.isOpenMap V hV,
    singleton_subset_iff.2 ⟨a, ha, rfl⟩, singleton_subset_iff.2 ⟨b, hb, rfl⟩,
    disjoint_image_of_injective he.injective hUV⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y]
  (W₁ : Type*) [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  (W₂ : Type*) [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]

/-- What is needed to glue two smooth manifolds with boundary along a common piece `Y` of their
boundaries: collars `Y × [0, ∞)` in both, smooth open embeddings whose zero sections, the
inclusions `y ↦ collar (y, 0)` of `Y` in the two boundaries, have closed images. The two collars
together give the tubular neighbourhood `CollarGluing.seam : Y × ℝ → CollarGluing.Space` of `Y`
in the glued manifold.

-/
structure CollarGluing [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
    [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂] where
  /-- The collar in the first manifold. -/
  collar₁ : Y × EuclideanHalfSpace 1 → W₁
  /-- The collar in the second manifold. -/
  collar₂ : Y × EuclideanHalfSpace 1 → W₂
  injective₁ : Injective collar₁
  injective₂ : Injective collar₂
  isLocalDiffeomorph₁ : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ collar₁
  isLocalDiffeomorph₂ : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ collar₂
  isClosed₁ : IsClosed (range fun y ↦ collar₁ (y, 0))
  isClosed₂ : IsClosed (range fun y ↦ collar₂ (y, 0))

variable {J Y W₁ W₂}
  [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]

namespace CollarGluing

variable (G : CollarGluing J Y W₁ W₂)

/-! ### The glued space -/

/-- Corresponding points of the two zero sections. -/
def Rel (a b : W₁ ⊕ W₂) : Prop :=
  ∃ y, a = Sum.inl (G.collar₁ (y, 0)) ∧ b = Sum.inr (G.collar₂ (y, 0))

/-- The glued space. -/
def Space : Type _ :=
  Quot G.Rel

instance : TopologicalSpace G.Space :=
  inferInstanceAs (TopologicalSpace (Quot G.Rel))

/-- The map from the first manifold to the glued space. -/
def inl (w : W₁) : G.Space :=
  Quot.mk _ (Sum.inl w)

/-- The map from the second manifold to the glued space. -/
def inr (w : W₂) : G.Space :=
  Quot.mk _ (Sum.inr w)

theorem mk_eq_mk_iff {a b : W₁ ⊕ W₂} :
    Quot.mk G.Rel a = Quot.mk G.Rel b ↔ a = b ∨ G.Rel a b ∨ G.Rel b a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h => exact .inr (.inl h)
    | refl x => exact .inl rfl
    | symm x y h ih =>
      rcases ih with ih | ih | ih
      exacts [.inl ih.symm, .inr (.inr ih), .inr (.inl ih)]
    | trans x y z h h' ih ih' =>
      rcases ih with rfl | ⟨y₁, rfl, rfl⟩ | ⟨y₁, rfl, rfl⟩
      · exact ih'
      · rcases ih' with rfl | ⟨y₂, h₁, -⟩ | ⟨y₂, rfl, h₂⟩
        · exact .inr (.inl ⟨y₁, rfl, rfl⟩)
        · exact absurd h₁ Sum.inr_ne_inl
        · obtain rfl := congrArg Prod.fst (G.injective₂ (Sum.inr_injective h₂))
          exact .inl rfl
      · rcases ih' with rfl | ⟨y₂, h₁, rfl⟩ | ⟨y₂, -, h₂⟩
        · exact .inr (.inr ⟨y₁, rfl, rfl⟩)
        · obtain rfl := congrArg Prod.fst (G.injective₁ (Sum.inl_injective h₁))
          exact .inl rfl
        · exact absurd h₂ Sum.inl_ne_inr
  · rintro (rfl | h | h)
    exacts [rfl, Quot.sound h, (Quot.sound h).symm]

theorem inl_injective : Injective G.inl := fun a b h ↦ by
  rcases G.mk_eq_mk_iff.1 h with h | ⟨y, -, h⟩ | ⟨y, -, h⟩
  exacts [Sum.inl_injective h, absurd h Sum.inl_ne_inr, absurd h Sum.inl_ne_inr]

theorem inr_injective : Injective G.inr := fun a b h ↦ by
  rcases G.mk_eq_mk_iff.1 h with h | ⟨y, h, -⟩ | ⟨y, h, -⟩
  exacts [Sum.inr_injective h, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]

theorem inl_eq_inr_iff {a : W₁} {b : W₂} :
    G.inl a = G.inr b ↔ ∃ y, a = G.collar₁ (y, 0) ∧ b = G.collar₂ (y, 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases G.mk_eq_mk_iff.1 h with h | ⟨y, h₁, h₂⟩ | ⟨y, h, -⟩
    exacts [absurd h Sum.inl_ne_inr, ⟨y, Sum.inl_injective h₁, Sum.inr_injective h₂⟩,
      absurd h Sum.inr_ne_inl]
  · rintro ⟨y, rfl, rfl⟩
    exact Quot.sound ⟨y, rfl, rfl⟩

theorem inl_collar_zero (y : Y) : G.inl (G.collar₁ (y, 0)) = G.inr (G.collar₂ (y, 0)) :=
  G.inl_eq_inr_iff.2 ⟨y, rfl, rfl⟩

theorem continuous_inl : Continuous G.inl :=
  continuous_quot_mk.comp _root_.continuous_inl

theorem continuous_inr : Continuous G.inr :=
  continuous_quot_mk.comp _root_.continuous_inr

theorem exists_inl_or_inr (p : G.Space) : (∃ w, G.inl w = p) ∨ ∃ w, G.inr w = p := by
  induction p using Quot.ind with
  | mk a =>
    cases a
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]

theorem isOpen_iff {s : Set G.Space} : IsOpen s ↔ IsOpen (G.inl ⁻¹' s) ∧ IsOpen (G.inr ⁻¹' s) :=
  isQuotientMap_quot_mk.isOpen_preimage.symm.trans isOpen_sum_iff

/-- The map out of the glued space given by maps that agree on the zero sections. -/
def desc {Z : Type*} (f₁ : W₁ → Z) (f₂ : W₂ → Z)
    (h : ∀ y, f₁ (G.collar₁ (y, 0)) = f₂ (G.collar₂ (y, 0))) : G.Space → Z :=
  Quot.lift (Sum.elim f₁ f₂) fun _ _ ⟨y, ha, hb⟩ ↦ by
    subst ha hb
    exact h y

@[simp]
theorem desc_inl {Z : Type*} (f₁ : W₁ → Z) (f₂ : W₂ → Z) (h) (w : W₁) :
    G.desc f₁ f₂ h (G.inl w) = f₁ w :=
  rfl

@[simp]
theorem desc_inr {Z : Type*} (f₁ : W₁ → Z) (f₂ : W₂ → Z) (h) (w : W₂) :
    G.desc f₁ f₂ h (G.inr w) = f₂ w :=
  rfl

theorem continuous_desc {Z : Type*} [TopologicalSpace Z] {f₁ : W₁ → Z} {f₂ : W₂ → Z} {h}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) : Continuous (G.desc f₁ f₂ h) :=
  continuous_quot_lift _ (h₁.sumElim h₂)

instance [CompactSpace W₁] [CompactSpace W₂] : CompactSpace G.Space :=
  inferInstanceAs (CompactSpace (Quot G.Rel))

/-! ### The seam -/

/-- The seam `Y × ℝ`: negative numbers run into the first collar, positive ones into the
second. -/
def seam (p : Y × ℝ) : G.Space :=
  if p.2 ≤ 0 then G.inl (G.collar₁ (p.1, halfLineMk (-p.2)))
  else G.inr (G.collar₂ (p.1, halfLineMk p.2))

theorem seam_of_nonpos {p : Y × ℝ} (h : p.2 ≤ 0) :
    G.seam p = G.inl (G.collar₁ (p.1, halfLineMk (-p.2))) :=
  if_pos h

theorem seam_of_nonneg {p : Y × ℝ} (h : 0 ≤ p.2) :
    G.seam p = G.inr (G.collar₂ (p.1, halfLineMk p.2)) := by
  rcases h.eq_or_lt with h | h
  · rw [G.seam_of_nonpos h.ge, ← h, neg_zero, halfLineMk_of_nonpos le_rfl, G.inl_collar_zero]
  · exact if_neg h.not_ge

theorem inl_collar₁ (y : Y) (x : EuclideanHalfSpace 1) :
    G.inl (G.collar₁ (y, x)) = G.seam (y, -halfLineCoord x) := by
  rw [G.seam_of_nonpos (neg_nonpos.2 (halfLineCoord_nonneg x))]
  simp

theorem inr_collar₂ (y : Y) (x : EuclideanHalfSpace 1) :
    G.inr (G.collar₂ (y, x)) = G.seam (y, halfLineCoord x) := by
  rw [G.seam_of_nonneg (halfLineCoord_nonneg x)]
  simp

theorem continuous_seam : Continuous G.seam := by
  refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp ↦ ?_
  · exact G.continuous_inl.comp <| G.isLocalDiffeomorph₁.contMDiff.continuous.comp <|
      continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd.neg)
  · exact G.continuous_inr.comp <| G.isLocalDiffeomorph₂.contMDiff.continuous.comp <|
      continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd)
  · rw [← G.seam_of_nonpos hp.le, ← G.seam_of_nonneg hp.ge]

theorem seam_eq_inl {p : Y × ℝ} {w : W₁} (h : G.seam p = G.inl w) :
    p.2 ≤ 0 ∧ G.collar₁ (p.1, halfLineMk (-p.2)) = w := by
  rcases le_or_gt p.2 0 with hp | hp
  · exact ⟨hp, G.inl_injective ((G.seam_of_nonpos hp).symm.trans h)⟩
  · rw [G.seam_of_nonneg hp.le, eq_comm, G.inl_eq_inr_iff] at h
    obtain ⟨y, -, h⟩ := h
    have := congrArg (halfLineCoord ∘ Prod.snd) (G.injective₂ h)
    simp [hp.le, hp.ne'] at this

theorem seam_eq_inr {p : Y × ℝ} {w : W₂} (h : G.seam p = G.inr w) :
    0 ≤ p.2 ∧ G.collar₂ (p.1, halfLineMk p.2) = w := by
  rcases le_or_gt 0 p.2 with hp | hp
  · exact ⟨hp, G.inr_injective ((G.seam_of_nonneg hp).symm.trans h)⟩
  · rw [G.seam_of_nonpos hp.le, G.inl_eq_inr_iff] at h
    obtain ⟨y, h, -⟩ := h
    have := congrArg (halfLineCoord ∘ Prod.snd) (G.injective₁ h)
    simp [hp.le, hp.ne] at this

theorem seam_injective : Injective G.seam := by
  intro p q h
  rcases le_or_gt p.2 0 with hp | hp
  · obtain ⟨hq, he⟩ := G.seam_eq_inl (h.symm.trans (G.seam_of_nonpos hp))
    have he := G.injective₁ he
    have he₂ := congrArg (halfLineCoord ∘ Prod.snd) he
    simp [hp, hq] at he₂
    exact Prod.ext (congrArg Prod.fst he).symm he₂.symm
  · obtain ⟨hq, he⟩ := G.seam_eq_inr (h.symm.trans (G.seam_of_nonneg hp.le))
    have he := G.injective₂ he
    have he₂ := congrArg (halfLineCoord ∘ Prod.snd) he
    simp [hp.le, hq] at he₂
    exact Prod.ext (congrArg Prod.fst he).symm he₂.symm

theorem isOpenMap_seam : IsOpenMap G.seam := by
  intro O hO
  refine G.isOpen_iff.2 ⟨?_, ?_⟩
  · have h : G.inl ⁻¹' (G.seam '' O) = G.collar₁ '' {p | (p.1, -halfLineCoord p.2) ∈ O} := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, hpw⟩
        obtain ⟨hp₀, rfl⟩ := G.seam_eq_inl hpw
        exact ⟨_, by simpa [hp₀] using hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, (G.inl_collar₁ p.1 p.2).symm⟩
    rw [h]
    exact G.isLocalDiffeomorph₁.isOpenMap _ <| hO.preimage <|
      continuous_fst.prodMk (continuous_halfLineCoord.comp continuous_snd).neg
  · have h : G.inr ⁻¹' (G.seam '' O) = G.collar₂ '' {p | (p.1, halfLineCoord p.2) ∈ O} := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, hpw⟩
        obtain ⟨hp₀, rfl⟩ := G.seam_eq_inr hpw
        exact ⟨_, by simpa [hp₀] using hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, (G.inr_collar₂ p.1 p.2).symm⟩
    rw [h]
    exact G.isLocalDiffeomorph₂.isOpenMap _ <| hO.preimage <|
      continuous_fst.prodMk (continuous_halfLineCoord.comp continuous_snd)

theorem isOpenEmbedding_seam : Topology.IsOpenEmbedding G.seam :=
  .of_continuous_injective_isOpenMap G.continuous_seam G.seam_injective G.isOpenMap_seam

/-! ### The pieces away from the seam -/

/-- The first manifold without the glued part of its boundary. -/
def away₁ : Opens W₁ :=
  ⟨(range fun y ↦ G.collar₁ (y, 0))ᶜ, G.isClosed₁.isOpen_compl⟩

/-- The second manifold without the glued part of its boundary. -/
def away₂ : Opens W₂ :=
  ⟨(range fun y ↦ G.collar₂ (y, 0))ᶜ, G.isClosed₂.isOpen_compl⟩

theorem inl_ne_inr {a : W₁} {b : W₂} (ha : a ∈ G.away₁) : G.inl a ≠ G.inr b := fun h ↦ by
  obtain ⟨y, rfl, -⟩ := G.inl_eq_inr_iff.1 h
  exact ha ⟨y, rfl⟩

theorem inr_ne_inl {a : W₁} {b : W₂} (hb : b ∈ G.away₂) : G.inr b ≠ G.inl a := fun h ↦ by
  obtain ⟨y, -, rfl⟩ := G.inl_eq_inr_iff.1 h.symm
  exact hb ⟨y, rfl⟩

theorem isOpenEmbedding_inl : Topology.IsOpenEmbedding fun w : G.away₁ ↦ G.inl w := by
  refine .of_continuous_injective_isOpenMap (G.continuous_inl.comp continuous_subtype_val)
    (G.inl_injective.comp Subtype.val_injective) fun O hO ↦ G.isOpen_iff.2 ⟨?_, ?_⟩
  · convert! G.away₁.isOpen.isOpenMap_subtype_val O hO using 1
    ext w
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, G.inl_injective h⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨v, hv, congrArg G.inl h⟩⟩
  · convert! isOpen_empty using 1
    ext w
    exact ⟨fun ⟨v, _, h⟩ ↦ G.inl_ne_inr v.2 h, False.elim⟩

theorem isOpenEmbedding_inr : Topology.IsOpenEmbedding fun w : G.away₂ ↦ G.inr w := by
  refine .of_continuous_injective_isOpenMap (G.continuous_inr.comp continuous_subtype_val)
    (G.inr_injective.comp Subtype.val_injective) fun O hO ↦ G.isOpen_iff.2 ⟨?_, ?_⟩
  · convert! isOpen_empty using 1
    ext w
    exact ⟨fun ⟨v, _, h⟩ ↦ G.inr_ne_inl v.2 h, False.elim⟩
  · convert! G.away₂.isOpen.isOpenMap_subtype_val O hO using 1
    ext w
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, G.inr_injective h⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨v, hv, congrArg G.inr h⟩⟩

theorem exists_piece (p : G.Space) :
    (∃ w : G.away₁, G.inl w = p) ∨ (∃ w : G.away₂, G.inr w = p) ∨ ∃ q, G.seam q = p := by
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases h : w ∈ G.away₁
    · exact .inl ⟨⟨w, h⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := not_not.1 h
      exact .inr (.inr ⟨_, (G.inl_collar₁ y 0).symm⟩)
  · by_cases h : w ∈ G.away₂
    · exact .inr (.inl ⟨⟨w, h⟩, rfl⟩)
    · obtain ⟨y, rfl⟩ := not_not.1 h
      exact .inr (.inr ⟨_, (G.inr_collar₂ y 0).symm⟩)

instance [T2Space Y] [WeaklyLocallyCompactSpace Y] [T2Space W₁] [T2Space W₂] :
    T2Space G.Space := by
  have seamInl (w : G.away₁) (q : Y × ℝ) (h : G.inl w ≠ G.seam q) :
      SeparatedNhds {G.inl (w : W₁)} {G.seam q} := by
    by_cases hw : (w : W₁) ∈ range G.collar₁
    · obtain ⟨⟨y, x⟩, hx⟩ := hw
      rw [← hx, G.inl_collar₁] at h ⊢
      exact separatedNhds_of_isOpenEmbedding G.isOpenEmbedding_seam _ _ h
    · obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q.1
      obtain ⟨r, hr⟩ := exists_gt |q.2|
      let C := G.collar₁ '' (K ×ˢ (halfLineMk '' Icc 0 r))
      have hC : IsClosed C := ((hK.prod (isCompact_Icc.image continuous_halfLineMk)).image
        G.isLocalDiffeomorph₁.contMDiff.continuous).isClosed
      refine ⟨(fun v : G.away₁ ↦ G.inl v) '' {v | (v : W₁) ∉ C},
        G.seam '' (interior K ×ˢ Ioo (-r) r),
        G.isOpenEmbedding_inl.isOpenMap _ (hC.isOpen_compl.preimage continuous_subtype_val),
        G.isOpenMap_seam _ (isOpen_interior.prod isOpen_Ioo),
        singleton_subset_iff.2 ⟨w, fun ⟨v, _, hv⟩ ↦ hw ⟨v, hv⟩, rfl⟩,
        singleton_subset_iff.2 ⟨q, ⟨mem_interior_iff_mem_nhds.2 hKq, abs_lt.1 hr⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨p, ⟨hp₁, hp₂⟩, hpv⟩
      obtain ⟨hp₀, he⟩ := G.seam_eq_inl hpv
      have : -p.2 ∈ Icc 0 r := ⟨neg_nonneg.2 hp₀, by linarith [hp₂.1]⟩
      exact hv ⟨_, ⟨interior_subset hp₁, mem_image_of_mem halfLineMk this⟩, he⟩
  have seamInr (w : G.away₂) (q : Y × ℝ) (h : G.inr w ≠ G.seam q) :
      SeparatedNhds {G.inr (w : W₂)} {G.seam q} := by
    by_cases hw : (w : W₂) ∈ range G.collar₂
    · obtain ⟨⟨y, x⟩, hx⟩ := hw
      rw [← hx, G.inr_collar₂] at h ⊢
      exact separatedNhds_of_isOpenEmbedding G.isOpenEmbedding_seam _ _ h
    · obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q.1
      obtain ⟨r, hr⟩ := exists_gt |q.2|
      let C := G.collar₂ '' (K ×ˢ (halfLineMk '' Icc 0 r))
      have hC : IsClosed C := ((hK.prod (isCompact_Icc.image continuous_halfLineMk)).image
        G.isLocalDiffeomorph₂.contMDiff.continuous).isClosed
      refine ⟨(fun v : G.away₂ ↦ G.inr v) '' {v | (v : W₂) ∉ C},
        G.seam '' (interior K ×ˢ Ioo (-r) r),
        G.isOpenEmbedding_inr.isOpenMap _ (hC.isOpen_compl.preimage continuous_subtype_val),
        G.isOpenMap_seam _ (isOpen_interior.prod isOpen_Ioo),
        singleton_subset_iff.2 ⟨w, fun ⟨v, _, hv⟩ ↦ hw ⟨v, hv⟩, rfl⟩,
        singleton_subset_iff.2 ⟨q, ⟨mem_interior_iff_mem_nhds.2 hKq, abs_lt.1 hr⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨p, ⟨hp₁, hp₂⟩, hpv⟩
      obtain ⟨hp₀, he⟩ := G.seam_eq_inr hpv
      have : p.2 ∈ Icc 0 r := ⟨hp₀, hp₂.2.le⟩
      exact hv ⟨_, ⟨interior_subset hp₁, mem_image_of_mem halfLineMk this⟩, he⟩
  have away (a : G.away₁) (b : G.away₂) : SeparatedNhds {G.inl (a : W₁)} {G.inr (b : W₂)} :=
    ⟨_, _, G.isOpenEmbedding_inl.isOpen_range, G.isOpenEmbedding_inr.isOpen_range,
      singleton_subset_iff.2 ⟨a, rfl⟩, singleton_subset_iff.2 ⟨b, rfl⟩,
      Set.disjoint_left.2 fun _ ⟨v, hv⟩ ⟨u, hu⟩ ↦ G.inl_ne_inr v.2 (hv.trans hu.symm)⟩
  refine ⟨fun p q h ↦ ?_⟩
  suffices SeparatedNhds {p} {q} by
    obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ := this
    exact ⟨U, V, hU, hV, singleton_subset_iff.1 hp, singleton_subset_iff.1 hq, hUV⟩
  rcases G.exists_piece p with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases G.exists_piece q with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  exacts [separatedNhds_of_isOpenEmbedding G.isOpenEmbedding_inl a b h, away a b, seamInl a b h, (away b a).symm,
    separatedNhds_of_isOpenEmbedding G.isOpenEmbedding_inr a b h, seamInr a b h, (seamInl b a h.symm).symm,
    (seamInr b a h.symm).symm, separatedNhds_of_isOpenEmbedding G.isOpenEmbedding_seam a b h]

/-! ### The smooth structure -/

variable (Y) in
/-- The open half `Y × (0, ∞)` of a collar, which charts the seam. -/
def strip : Opens (Y × EuclideanHalfSpace 1) :=
  ⟨{p | 0 < halfLineCoord p.2}, isOpen_lt continuous_const
    (continuous_halfLineCoord.comp continuous_snd)⟩

/-- The identification of `Y × (0, ∞)` with `Y × ℝ` by the logarithm. -/
def stripLog (p : strip Y) : Y × ℝ :=
  (p.1.1, Real.log (halfLineCoord p.1.2))

theorem stripLog_injective : Injective (stripLog (Y := Y)) := fun p q h ↦
  Subtype.ext <| Prod.ext (Prod.mk.inj h).1 <| halfLineCoord_injective <|
    Real.log_injOn_pos p.2 q.2 (Prod.mk.inj h).2

theorem stripLog_surjective : Surjective (stripLog (Y := Y)) := fun q ↦
  ⟨⟨(q.1, halfLineMk (Real.exp q.2)), lt_max_of_lt_left (Real.exp_pos _)⟩,
    Prod.ext rfl (by simp [stripLog, (Real.exp_pos q.2).le])⟩

omit [IsManifold J ∞ Y] in
theorem isLocalDiffeomorph_stripLog :
    IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) ∞ (stripLog (Y := Y)) := fun p ↦ by
  have hlog : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ Real.log (halfLineCoord p.1.2) :=
    ⟨{ toPartialEquiv := Real.expPartialHomeomorph.symm.toPartialEquiv
       open_source := isOpen_Ioi
       open_target := isOpen_univ
       contMDiffOn_toFun := ((Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne')).contMDiffOn
       contMDiffOn_invFun := Real.contDiff_exp.contMDiff.contMDiffOn }, p.2, fun _ _ ↦ rfl⟩
  exact (((strip Y).isLocalDiffeomorph_val' p).comp (K := J.prod 𝓘(ℝ)) (P := Y × ℝ)
    (((Diffeomorph.refl J Y ∞).isLocalDiffeomorph p.1.1).prodMap'
      ((isLocalDiffeomorphAt_halfLineCoord p.2).comp (K := 𝓘(ℝ)) (P := ℝ) hlog)))

/-- The map from the disjoint union of the three pieces onto the glued space. -/
def cover : (G.away₁ ⊕ G.away₂) ⊕ strip Y → G.Space :=
  Sum.elim (Sum.elim (fun w ↦ G.inl w) fun w ↦ G.inr w) (G.seam ∘ stripLog)

theorem isLocalHomeomorph_cover : IsLocalHomeomorph G.cover := by
  have e : Topology.IsOpenEmbedding (G.seam ∘ stripLog) :=
    (isLocalDiffeomorph_stripLog (J := J)).isLocalHomeomorph.isOpenEmbedding_of_injective
      stripLog_injective |> G.isOpenEmbedding_seam.comp
  rintro ((a | b) | p)
  · exact exists_openPartialHomeomorph (ι := fun a : G.away₁ ↦ (Sum.inl (Sum.inl a) : (G.away₁ ⊕ G.away₂) ⊕ strip Y))
      (IsOpenEmbedding.inl.comp IsOpenEmbedding.inl) G.isOpenEmbedding_inl rfl a
  · exact exists_openPartialHomeomorph (ι := fun b : G.away₂ ↦ (Sum.inl (Sum.inr b) : (G.away₁ ⊕ G.away₂) ⊕ strip Y))
      (IsOpenEmbedding.inl.comp IsOpenEmbedding.inr) G.isOpenEmbedding_inr rfl b
  · exact exists_openPartialHomeomorph IsOpenEmbedding.inr e rfl p

theorem surjective_cover : Surjective G.cover := fun q ↦ by
  rcases G.exists_piece q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨.inl (.inl w), rfl⟩
  · exact ⟨.inl (.inr w), rfl⟩
  · obtain ⟨p, rfl⟩ := stripLog_surjective r
    exact ⟨.inr p, rfl⟩

theorem hasSmoothLifts_cover : HasSmoothLifts (J.prod (𝓡∂ 1)) ∞ G.cover := by
  refine HasSmoothLifts.sumElim (HasSmoothLifts.sumElim G.isOpenEmbedding_inl.injective.hasSmoothLifts'
      G.isOpenEmbedding_inr.injective.hasSmoothLifts'
      fun b a h ↦ absurd h (G.inr_ne_inl b.2))
    (G.seam_injective.comp stripLog_injective).hasSmoothLifts' ?_
  intro p a h
  have hp := (isLocalDiffeomorph_stripLog (J := J) p)
  rcases a with a | b
  · obtain ⟨h₀, ha⟩ := G.seam_eq_inl h
    have h₁ : (stripLog p).2 < 0 := h₀.lt_of_ne fun h₁ ↦
      a.2 ⟨(stripLog p).1, by simp [← ha, h₁, halfLineMk_of_nonpos]⟩
    have hφ := ((hp.comp (K := J.prod 𝓘(ℝ)) (P := Y × ℝ)
      (((Diffeomorph.refl J Y ∞).isLocalDiffeomorph (stripLog p).1).prodMap'
        (isLocalDiffeomorphAt_neg (stripLog p).2))).comp (K := J.prod (𝓡∂ 1))
      (P := Y × EuclideanHalfSpace 1)
      (((Diffeomorph.refl J Y ∞).isLocalDiffeomorph (stripLog p).1).prodMap'
        (isLocalDiffeomorphAt_halfLineMk (neg_pos.2 h₁)))).comp (K := J.prod (𝓡∂ 1)) (P := W₁)
      (G.isLocalDiffeomorph₁ _)
    obtain ⟨g, hg, hgp, hgφ⟩ := G.away₁.exists_isLocalDiffeomorphAt_lift' hφ ha
    refine ⟨Sum.inl ∘ g, hg.comp (K := J.prod (𝓡∂ 1)) (P := G.away₁ ⊕ G.away₂)
      (isLocalDiffeomorph_inl _), congrArg Sum.inl hgp, ?_⟩
    filter_upwards [hgφ, hp.contMDiffAt.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_snd continuous_const).mem_nhds h₁)] with z hz hz'
    exact (congrArg G.inl hz).trans (G.seam_of_nonpos (p := stripLog z) hz'.le).symm
  · obtain ⟨h₀, hb⟩ := G.seam_eq_inr h
    have h₁ : 0 < (stripLog p).2 := h₀.lt_of_ne fun h₁ ↦
      b.2 ⟨(stripLog p).1, by simp [← hb, ← h₁, halfLineMk_of_nonpos]⟩
    have hφ := (hp.comp (K := J.prod (𝓡∂ 1)) (P := Y × EuclideanHalfSpace 1)
      (((Diffeomorph.refl J Y ∞).isLocalDiffeomorph (stripLog p).1).prodMap'
        (isLocalDiffeomorphAt_halfLineMk h₁))).comp (K := J.prod (𝓡∂ 1)) (P := W₂)
      (G.isLocalDiffeomorph₂ _)
    obtain ⟨g, hg, hgp, hgφ⟩ := G.away₂.exists_isLocalDiffeomorphAt_lift' hφ hb
    refine ⟨Sum.inr ∘ g, hg.comp (K := J.prod (𝓡∂ 1)) (P := G.away₁ ⊕ G.away₂)
      (isLocalDiffeomorph_inr _), congrArg Sum.inr hgp, ?_⟩
    filter_upwards [hgφ, hp.contMDiffAt.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_const continuous_snd).mem_nhds h₁)] with z hz hz'
    exact (congrArg G.inr hz).trans (G.seam_of_nonneg (p := stripLog z) hz'.le).symm

instance : ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) G.Space :=
  G.isLocalHomeomorph_cover.chartedSpace G.surjective_cover

section

instance : IsManifold (J.prod (𝓡∂ 1)) ∞ G.Space :=
  G.hasSmoothLifts_cover.isManifold G.isLocalHomeomorph_cover G.surjective_cover

theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ G.cover :=
  G.hasSmoothLifts_cover.isLocalDiffeomorph G.isLocalHomeomorph_cover G.surjective_cover

/-- Away from the zero section the inclusion of the first manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inl {w : W₁} (hw : w ∈ G.away₁) :
    IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ G.inl w :=
  (G.away₁.isLocalDiffeomorph_val' ⟨w, hw⟩).of_comp_localInverse
    (((isLocalDiffeomorph_inl (M' := G.away₂) (⟨w, hw⟩ : G.away₁)).comp
      (K := J.prod (𝓡∂ 1)) (P := (G.away₁ ⊕ G.away₂) ⊕ strip Y) (isLocalDiffeomorph_inl _)).comp
        (K := J.prod (𝓡∂ 1)) (P := G.Space) (G.isLocalDiffeomorph_cover _))

/-- Away from the zero section the inclusion of the second manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inr {w : W₂} (hw : w ∈ G.away₂) :
    IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ G.inr w :=
  (G.away₂.isLocalDiffeomorph_val' ⟨w, hw⟩).of_comp_localInverse
    (((isLocalDiffeomorph_inr (M' := G.away₁) (⟨w, hw⟩ : G.away₂)).comp
      (K := J.prod (𝓡∂ 1)) (P := (G.away₁ ⊕ G.away₂) ⊕ strip Y) (isLocalDiffeomorph_inl _)).comp
        (K := J.prod (𝓡∂ 1)) (P := G.Space) (G.isLocalDiffeomorph_cover _))

/-- The seam is a local diffeomorphism from `Y × ℝ`. -/
theorem isLocalDiffeomorph_seam :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ)) (J.prod (𝓡∂ 1)) ∞ G.seam := fun q ↦ by
  obtain ⟨p, rfl⟩ := stripLog_surjective q
  exact (isLocalDiffeomorph_stripLog (J := J) p).of_comp_localInverse
    ((isLocalDiffeomorph_inr (M' := G.away₁ ⊕ G.away₂) p).comp (K := J.prod (𝓡∂ 1))
      (P := G.Space) (G.isLocalDiffeomorph_cover _))

/-- A map out of the glued space is smooth exactly when its restrictions to the pieces are. -/
theorem contMDiff_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace H' Z] {f : G.Space → Z} :
    ContMDiff (J.prod (𝓡∂ 1)) K ∞ f ↔
      (∀ w ∈ G.away₁, ContMDiffAt (J.prod (𝓡∂ 1)) K ∞ (f ∘ G.inl) w) ∧
      (∀ w ∈ G.away₂, ContMDiffAt (J.prod (𝓡∂ 1)) K ∞ (f ∘ G.inr) w) ∧
      ContMDiff (J.prod 𝓘(ℝ)) K ∞ (f ∘ G.seam) := by
  refine ⟨fun h ↦ ⟨fun w hw ↦ (G.isLocalDiffeomorphAt_inl hw).contMDiffAt_comp_iff_o'.2 (h _),
    fun w hw ↦ (G.isLocalDiffeomorphAt_inr hw).contMDiffAt_comp_iff_o'.2 (h _),
    h.comp G.isLocalDiffeomorph_seam.contMDiff⟩, fun ⟨h₁, h₂, h₃⟩ p ↦ ?_⟩
  rcases G.exists_piece p with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨q, rfl⟩
  · exact (G.isLocalDiffeomorphAt_inl w.2).contMDiffAt_comp_iff_o'.1 (h₁ _ w.2)
  · exact (G.isLocalDiffeomorphAt_inr w.2).contMDiffAt_comp_iff_o'.1 (h₂ _ w.2)
  · exact (G.isLocalDiffeomorph_seam q).contMDiffAt_comp_iff_o'.1 (h₃ q)

theorem isBoundaryPoint_inl {w : W₁} (hw : w ∈ G.away₁) :
    (J.prod (𝓡∂ 1)).IsBoundaryPoint (G.inl w) ↔ (J.prod (𝓡∂ 1)).IsBoundaryPoint w :=
  ((G.isLocalDiffeomorphAt_inl hw).isBoundaryPoint_iff (by simp)).symm

theorem isBoundaryPoint_inr {w : W₂} (hw : w ∈ G.away₂) :
    (J.prod (𝓡∂ 1)).IsBoundaryPoint (G.inr w) ↔ (J.prod (𝓡∂ 1)).IsBoundaryPoint w :=
  ((G.isLocalDiffeomorphAt_inr hw).isBoundaryPoint_iff (by simp)).symm

variable [BoundarylessManifold J Y]

theorem isInteriorPoint_seam (q : Y × ℝ) : (J.prod (𝓡∂ 1)).IsInteriorPoint (G.seam q) :=
  ((G.isLocalDiffeomorph_seam q).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The boundary of the glued space is the unglued part of the two boundaries. -/
theorem boundary_eq : (J.prod (𝓡∂ 1)).boundary G.Space =
    G.inl '' ((J.prod (𝓡∂ 1)).boundary W₁ ∩ G.away₁) ∪
      G.inr '' ((J.prod (𝓡∂ 1)).boundary W₂ ∩ G.away₂) := by
  ext p
  constructor
  · intro hp
    rcases G.exists_piece p with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · exact .inl ⟨w, ⟨(G.isBoundaryPoint_inl w.2).1 hp, w.2⟩, rfl⟩
    · exact .inr ⟨w, ⟨(G.isBoundaryPoint_inr w.2).1 hp, w.2⟩, rfl⟩
    · exact absurd hp (((J.prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (G.isInteriorPoint_seam q))
  · rintro (⟨w, ⟨hw, hw'⟩, rfl⟩ | ⟨w, ⟨hw, hw'⟩, rfl⟩)
    exacts [(G.isBoundaryPoint_inl hw').2 hw, (G.isBoundaryPoint_inr hw').2 hw]

end

end CollarGluing

end Port.Manifold
