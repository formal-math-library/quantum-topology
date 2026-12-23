/-
The hyperplane labelling over a graph on an initial segment of the natural numbers.
-/
import Canon.Lemmas.Topology.CubeComplex.Labelling.Hyperplanes
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# The hyperplane labelling of a compact special cube complex

An isomorphism of graphs gives an isomorphism of the right-angled Artin groups that keeps the
length. So the labelling of a compact special cube complex by its hyperplanes can be taken in the
group of a graph on `Fin n`.
-/

universe u w

namespace SimpleGraph.RightAngledArtinGroup

variable {V : Type u} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The homomorphism of right-angled Artin groups induced by a homomorphism of graphs. -/
def mapHom (φ : G →g H) : G.RightAngledArtinGroup →* H.RightAngledArtinGroup :=
  PresentedGroup.toGroup (f := fun v => H.artinGenerator (φ v)) <| by
    rintro r ⟨a, b, hab, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of,
      (commute_artinGenerator H (φ.map_adj hab)).eq]
    simp

/-- The image of a generator. -/
theorem mapHom_artinGenerator (φ : G →g H) (v : V) :
    mapHom φ (G.artinGenerator v) = H.artinGenerator (φ v) :=
  PresentedGroup.toGroup.of _

/-- The image of a word. -/
theorem mapHom_wordProd (φ : G →g H) (w : List (V × Bool)) :
    mapHom φ (wordProd G w) = wordProd H (w.map fun x => (φ x.1, x.2)) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [wordProd_cons, map_mul, ih, List.map_cons, wordProd_cons]
    rcases x with ⟨v, _ | _⟩ <;> simp [letterVal, mapHom_artinGenerator]

/-- A map of graphs does not increase the length. -/
theorem length_mapHom_le (φ : G →g H) (g : G.RightAngledArtinGroup) :
    length (mapHom φ g) ≤ length g := by
  have h := length_wordProd_le (G := H) ((normalWord g).map fun x => (φ x.1, x.2))
  rwa [← mapHom_wordProd, wordProd_normalWord, List.length_map] at h

/-- The isomorphism of right-angled Artin groups induced by an isomorphism of graphs. -/
def mapEquiv (e : G ≃g H) : G.RightAngledArtinGroup ≃* H.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv (mapHom e.toHom) (mapHom e.symm.toHom)
    (PresentedGroup.ext fun v => by
      show mapHom e.symm.toHom (mapHom e.toHom (G.artinGenerator v)) = G.artinGenerator v
      rw [mapHom_artinGenerator, mapHom_artinGenerator]
      simp)
    (PresentedGroup.ext fun v => by
      show mapHom e.toHom (mapHom e.symm.toHom (H.artinGenerator v)) = H.artinGenerator v
      rw [mapHom_artinGenerator, mapHom_artinGenerator]
      simp)

/-- An isomorphism of graphs keeps the length. -/
theorem length_mapEquiv (e : G ≃g H) (g : G.RightAngledArtinGroup) :
    length (mapEquiv e g) = length g := by
  refine le_antisymm (length_mapHom_le e.toHom g) ?_
  conv_lhs => rw [← (mapEquiv e).symm_apply_apply g]
  exact length_mapHom_le e.symm.toHom (mapEquiv e g)

/-- An isomorphism of graphs keeps betweenness. -/
theorem between_mapEquiv (e : G ≃g H) {a m b : G.RightAngledArtinGroup} :
    Between (mapEquiv e a) (mapEquiv e m) (mapEquiv e b) ↔ Between a m b := by
  simp only [Between, ← map_inv, ← map_mul, length_mapEquiv]

end SimpleGraph.RightAngledArtinGroup

namespace CubeComplex

open SimpleGraph.RightAngledArtinGroup

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

namespace Labelling

variable {G G' : Type*} [Group G] [Group G'] (Λ : K.Labelling G) (e : G ≃* G')

/-- A labelling carried along an isomorphism of groups. -/
def congr : K.Labelling G' where
  lab a := e (Λ.lab a)
  lab_reverse a := by rw [Λ.lab_reverse, map_inv]
  lab_opposite a b h := by rw [Λ.lab_opposite a b h]
  lab_commute a b h := (Λ.lab_commute a b h).map e

/-- The corner labels of the carried labelling. -/
theorem congr_cornerLabel {n : ℕ} (c : K.cell n) (v : Fin n → Bool) :
    (Λ.congr e).cornerLabel c v = e (Λ.cornerLabel c v) := by
  rw [cornerLabel, cornerLabel, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
  simp only [cornerFactor, sideLabel]
  split_ifs
  · rfl
  · simp

/-- Reaching for the carried labelling. -/
theorem congr_reach_iff {x v : X} {g : G'} :
    (Λ.congr e).Reach x v g ↔ Λ.Reach x v (e.symm g) := by
  constructor
  · intro h
    have := h.lift (fun p : X × G' => (p.1, e.symm p.2)) (p := Λ.Step) fun p q ⟨a, h1, h2, h3⟩ =>
      ⟨a, h1, h2, by simp [h3, congr]⟩
    simpa [Reach, Function.onFun] using this
  · intro h
    have := h.lift (fun p : X × G => (p.1, e p.2)) (p := (Λ.congr e).Step)
      fun p q ⟨a, h1, h2, h3⟩ => ⟨a, h1, h2, by simp [h3, congr]⟩
    simpa [Reach, Function.onFun] using this

/-- Carrying a developing labelling along an isomorphism gives a developing one. -/
theorem IsDeveloping.congr {x : X} {len : G → ℕ} (h : Λ.IsDeveloping x len) {len' : G' → ℕ}
    (hlen : ∀ g, len' (e g) = len g) : (Λ.congr e).IsDeveloping x len' := by
  have hl : ∀ g, len' g = len (e.symm g) := fun g => by rw [← hlen, e.apply_symm_apply]
  refine ⟨fun v v' g hv hv' => h.endpoint_unique v v' _ ((Λ.congr_reach_iff e).1 hv)
    ((Λ.congr_reach_iff e).1 hv'), fun N => ?_, fun v g a hv ha => ?_, fun v g hv hg => ?_,
    fun v g a b hv ha hb hne h1 h2 => ?_, fun n c v v' hvv => ?_⟩
  · refine ((h.finite_le N).image e).subset ?_
    rintro g ⟨⟨v, hv⟩, hN⟩
    exact ⟨e.symm g, ⟨⟨v, (Λ.congr_reach_iff e).1 hv⟩, hl g ▸ hN⟩, by simp⟩
  · simpa [hl, Labelling.congr] using h.length_ne v _ a ((Λ.congr_reach_iff e).1 hv) ha
  · obtain ⟨a, ha, hlt⟩ := h.exists_down v _ ((Λ.congr_reach_iff e).1 hv) (by simpa using hg)
    exact ⟨a, ha, by simpa [hl, Labelling.congr] using hlt⟩
  · simp only [hl, Labelling.congr, map_mul, e.symm_apply_apply] at h1 h2 ⊢
    exact h.down_square v _ a b ((Λ.congr_reach_iff e).1 hv) ha hb hne h1 h2
  · rw [congr_cornerLabel, congr_cornerLabel] at hvv
    exact h.cornerLabel_injective n c (e.injective hvv)

end Labelling

/-- A compact special cube complex has a labelling in the right-angled Artin group of a finite
graph that develops it at every point, with convex sets of reached labels. -/
theorem IsSpecial.exists_labelling [CompactSpace X] (h : K.IsSpecial) :
    ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)) (L : K.Labelling Γ.RightAngledArtinGroup),
      (∀ x, L.IsDeveloping x length) ∧
      ∀ x v v' g g' m, L.Reach x v g → L.Reach x v' g' → Between g m g' →
        ∃ u, L.Reach x u m := by
  have := finite_hyperplane (K := K)
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin K.Hyperplane
  let e : K.crossingGraph ≃g K.crossingGraph.map f.toEmbedding :=
    SimpleGraph.Iso.map f K.crossingGraph
  refine ⟨n, _, h.labelling.congr (mapEquiv e),
    fun x => (h.isDeveloping x).congr _ _ (length_mapEquiv e), fun x v v' g g' m hg hg' hm => ?_⟩
  rw [Labelling.congr_reach_iff] at hg hg'
  obtain ⟨u, hu⟩ := h.exists_reach_of_between hg hg' ((between_mapEquiv e).1 (by simpa using hm))
    (m := (mapEquiv e).symm m)
  exact ⟨u, (Labelling.congr_reach_iff _ _).2 hu⟩

end CubeComplex
