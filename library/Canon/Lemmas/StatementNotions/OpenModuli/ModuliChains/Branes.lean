/-
Chains on moduli spaces of open surfaces along a map of branes.
-/
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Chains
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Coefficients
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Sections
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Surfaces
import Canon.StatementNotions.OpenModuli.ModuliChains

/-!
# Chains on moduli spaces of open surfaces along a map of branes

A map `f` of sets of branes changes the labels of surfaces.  The determinant lines do not depend on
the labels, so it gives a functor of the categories of chains.

## Main definitions

* `StatementNotions.OpenModuli.OpenClosedFamily.mapBranes`: families of surfaces with new labels.
* `StatementNotions.OpenModuli.ModuliChains.mapBranes`: the functor.
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Set Topology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Pairs

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  {A : Set S} {B : Set T} {C : Set Z} {f : C(S, T)} {g : C(T, Z)} {hf : MapsTo f A B}
  {hg : MapsTo g B C}

theorem bijective_map_comp {i : ℕ} (h : Bijective (relativeCohomology.map ℤ ℤ i f hf))
    (h' : Bijective (relativeCohomology.map ℤ ℤ i g hg)) (hk : MapsTo (g.comp f) A C) :
    Bijective (relativeCohomology.map ℤ ℤ i (g.comp f) hk) := by
  convert h.comp h' using 1
  exact funext fun c => (relativeCohomology.map_map ℤ ℤ i g f hg hf _ hk).symm

theorem IsLineIso.comp (h : IsLineIso f hf) (h' : IsLineIso g hg) :
    IsLineIso (g.comp f) (hg.comp hf) :=
  ⟨fun i hi => bijective_map_comp (h.1 i hi) (h'.1 i hi) _, bijective_map_comp h.2 h'.2 _⟩

end Pairs

variable {L L' : Type u} (f : L → L')

namespace OpenClosedFamily

variable {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- A family of surfaces with `f` applied to its branes. -/
def mapBranes (X : OpenClosedFamily α β n) :
    OpenClosedFamily (mapBoundary f α) (mapBoundary f β) n where
  carrier := X.carrier
  J := X.J
  isComplexFamily := X.isComplexFamily
  incoming := X.incoming
  isCollar_incoming := X.isCollar_incoming
  tendsto_incoming := X.tendsto_incoming
  incoming_ne := X.incoming_ne
  outgoing := X.outgoing
  isCollar_outgoing := X.isCollar_outgoing
  tendsto_outgoing := X.tendsto_outgoing
  outgoing_ne := X.outgoing_ne
  radius_le_radius := X.radius_le_radius
  isCompact_core := X.isCompact_core
  nonempty_boundary := X.nonempty_boundary
  label x := f (X.label x)
  isLocallyConstant_label := X.isLocallyConstant_label.comp f
  label_incoming i b z x h := (congrArg f (X.label_incoming i b z x h)).trans (apply_ite f _ _ _)
  label_outgoing j b z x h := (congrArg f (X.label_outgoing j b z x h)).trans (apply_ite f _ _ _)

variable {f}

theorem IsSmoothEmbedding.mapBranes {α' β' : OpenClosedBoundary L} {X : OpenClosedFamily α β n}
    {Y : OpenClosedFamily α' β' n} {φ} (h : IsSmoothEmbedding X Y φ) :
    IsSmoothEmbedding (X.mapBranes f) (Y.mapBranes f) φ :=
  ⟨h.1, h.2.1, fun b x y hy => congrArg f (h.2.2 b x y hy)⟩

theorem IsIso.mapBranes {X Y : OpenClosedFamily α β n} {φ} (h : X.IsIso Y φ) :
    (X.mapBranes f).IsIso (Y.mapBranes f) φ :=
  ⟨h.1.mapBranes, h.2, h.3, h.4, h.5⟩

theorem IsComposite.mapBranes {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i j} (h : IsComposite X Y Z i j) :
    IsComposite (X.mapBranes f) (Y.mapBranes f) (Z.mapBranes f) i j :=
  ⟨⟨h.1.1.mapBranes, h.1.2⟩, ⟨h.2.1.mapBranes, h.2.2⟩, h.3, h.4, h.5, h.6⟩

variable (f) (X : OpenClosedFamily α β n)

/-- The total space of a family does not depend on the branes. -/
def branesMap : C(ExtendedSimplex n × (X.mapBranes f).carrier, ExtendedSimplex n × X.carrier) :=
  ⟨fun q => q, continuous_id⟩

theorem mem_outgoingPart_mapBranes (q : ExtendedSimplex n × (X.mapBranes f).carrier) :
    q ∈ (X.mapBranes f).outgoingPart ↔ X.branesMap f q ∈ X.outgoingPart := Iff.rfl

theorem mapsTo_branesMap :
    MapsTo (X.branesMap f) (X.mapBranes f).outgoingPart X.outgoingPart := fun _ => id

theorem isOpenEmbedding_branesMap : IsOpenEmbedding (X.branesMap f) := .id

theorem surjective_branesMap : Surjective (X.branesMap f) := surjective_id

theorem bijective_branesMap : ∀ i < 2,
    Bijective (relativeCohomology.map ℤ ℤ i (X.branesMap f) (X.mapsTo_branesMap f)) :=
  bijective_map_of_isQuis (isQuis_relRestrict (X.isOpenEmbedding_branesMap f)
    (X.surjective_branesMap f) (X.mem_outgoingPart_mapBranes f))

theorem isLineIso_branesMap : IsLineIso (X.branesMap f) (X.mapsTo_branesMap f) :=
  ⟨bijective_map_of_isQuis (isQuis_relRestrict (X.isOpenEmbedding_branesMap f)
    (X.surjective_branesMap f) fun _ => Iff.rfl), bijective_map_of_isQuis (isQuis_relRestrict
      (f := restrictPair (X.branesMap f) (X.mapsTo_branesMap f)) .id surjective_id fun _ => Iff.rfl)
        0 two_pos⟩

end OpenClosedFamily

variable {K : Type u} [CommRing K] {d e e' : ℤ} {m n : ℕ}

section Sections

variable {α β : OpenClosedBoundary L}

/-- A map of simplices with `f` applied to the branes. -/
def ModuliSimplex.mapBranes {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (g : X.simplex ⟶ Y.simplex) : (X.mapBranes f).simplex ⟶ (Y.mapBranes f).simplex :=
  ⟨g.1, g.2.mapBranes⟩

namespace OpenClosedFamily

/-- The sections of the determinant lines do not depend on the branes. -/
def mapSections (X : OpenClosedFamily α β n) :
    X.detSections K d e →ₗ[K] (X.mapBranes f).detSections K d e :=
  (surfaceLine.pull _ _ (X.isLineIso_branesMap f)).restrict
    fun _ hs h => (congrArg _ (hs h)).trans (map_zero _)

theorem mapSections_map {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (g : X.simplex ⟶ Y.simplex) (s : Y.detSections K d e) :
    X.mapSections f ((detSystem K d α β).map g.op e s) =
      (detSystem K d _ _).map (ModuliSimplex.mapBranes f g).op e (Y.mapSections f s) :=
  have hg := ModuliSimplex.isLineIso_total g
  have hk := (X.isLineIso_branesMap f).comp hg
  have h : (ModuliSimplex.total g).comp (X.branesMap f) =
    (Y.branesMap f).comp (ModuliSimplex.total (ModuliSimplex.mapBranes f g)) :=
      ContinuousMap.ext fun _ => rfl
  Subtype.ext ((surfaceLine.pull_of_eq_comp (hf' := X.isLineIso_branesMap f) (hg' := hg)
    (hk' := hk) rfl s.1).symm.trans (surfaceLine.pull_of_eq_comp
      (hf' := ModuliSimplex.isLineIso_total (ModuliSimplex.mapBranes f g))
        (hg' := Y.isLineIso_branesMap f) (hk' := hk) h s.1))

end OpenClosedFamily

end Sections

/-- A boundary type without closed boundaries with `f` applied to its branes. -/
abbrev OpenBoundary.mapBranes (α : OpenBoundary L) : OpenBoundary L' := ⟨mapBoundary f α.1, α.2⟩

variable {α β γ : OpenBoundary L}

namespace TwistedSimplex

/-- A family of surfaces with `f` applied to its branes, with the same section. -/
def mapBranes (x : TwistedSimplex (det K d α β) n e) :
    TwistedSimplex (det K d (α.mapBranes f) (β.mapBranes f)) n e :=
  ⟨x.1.mapBranes f, x.1.mapSections f x.2⟩

theorem mapBranes_comap (x : TwistedSimplex (det K d α β) n e) (θ : Fin (m + 1) → Fin (n + 1)) :
    mapBranes f (x.comap θ) = (mapBranes f x).comap θ :=
  congrArg (Sigma.mk ((x.1.mapBranes f).comap θ))
    (OpenClosedFamily.mapSections_map f (ModuliSimplex.proj θ x.1) x.2)

theorem line_mapBranes (x : TwistedSimplex (det K d α β) n e) : line (mapBranes f x) =
    pairLine.pull _ (x.1.mapsTo_branesMap f) (x.1.bijective_branesMap f) x.line :=
  OpenClosedFamily.isRelative_iff.1 ((OpenClosedFamily.isRelative_iff.2 rfl).pull
    (x.1.isLineIso_branesMap f) (x.1.bijective_branesMap f))

theorem IsComposite.mapBranes {x : TwistedSimplex (det K d α β) n e'}
    {y : TwistedSimplex (det K d β γ) n e} {z : TwistedSimplex (det K d α γ) n (e + e')}
    (h : y.IsComposite x z) : IsComposite (mapBranes f y) (mapBranes f x) (mapBranes f z) := by
  have hl {α β : OpenBoundary L} {e : ℤ} {x : TwistedSimplex (det K d α β) n e} {o r}
      (h : x.line = r • PairOrientation.power K d o) :=
    (line_mapBranes f x).trans (PairOrientation.pull_smul_power (x.1.bijective_branesMap f) h)
  obtain ⟨i, j, h, H⟩ := h
  have h' : OpenClosedFamily.IsComposite (TwistedSimplex.mapBranes f x).1
    (TwistedSimplex.mapBranes f y).1 (TwistedSimplex.mapBranes f z).1 i j := h.mapBranes
  obtain ⟨o, o', o'', r, r', ⟨u, v, hu, hv, ho⟩, hx, hy, hz⟩ := H.glues
  obtain ⟨u', v', hp', hu', hv'⟩ := (OpenClosedFamily.isComposite_toOpen_iff.2 h').isPieces
  obtain ⟨w, w', hp, hw, hw'⟩ := (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPieces
  obtain rfl : w = u := ContinuousMap.ext fun q => (hw q).trans (hu q).symm
  obtain rfl : w' = v := ContinuousMap.ext fun q => (hw' q).trans (hv q).symm
  obtain ⟨a⟩ := x.1.toOpen.nonempty_res
  obtain ⟨b⟩ := y.1.toOpen.nonempty_res
  obtain ⟨c⟩ := z.1.toOpen.nonempty_res
  exact ⟨i, j, h', (isGlued_composite_iff h').2 ⟨_, _, _, r, r', ⟨u', v', hu', hv',
    hp.isGlued_pull hp' _ _ _ (fun q => (hu' q).trans (hu q).symm)
      (fun q => (hv' q).trans (hv q).symm) a b c ho⟩, hl hx, hl hy, hl hz⟩⟩

theorem IsStrip.mapBranes {x : TwistedSimplex (det K d α β) n 0} {g : BoundaryIso α.1 β.1}
    (h : x.IsStrip g) : IsStrip (g.mapBranes f) (mapBranes f x) := by
  obtain ⟨h', -⟩ := h.line_eq
  obtain ⟨b, c, -⟩ := Orientation.isOne_toPair.2 h'.isOne_one
  have h₁ : OpenClosedFamily.IsStrip (g.mapBranes f) (TwistedSimplex.mapBranes f x).1 := h.1
  let E (i : ℕ) (hi : i < 2) := LinearEquiv.ofBijective _ (x.1.bijective_branesMap f i hi)
  have h₂ : (pairLine.pull _ (x.1.mapsTo_branesMap f) (x.1.bijective_branesMap f) x.line).1 0 0
      (b.map (E 0 two_pos)) (c.map (E 1 one_lt_two)) = 1 :=
    (congrArg₂ (x.line.1 0 0) (map_map_symm _ b) (map_map_symm _ c)).trans
      ((isStrip_iff b c).1 h).2
  exact (isStrip_iff (x := TwistedSimplex.mapBranes f x) _ _).2 ⟨h₁, (congrArg
    (fun t : pairLine K d (x.1.mapBranes f).outgoingPart => t.1 0 0 _ _)
      (line_mapBranes f x)).trans h₂⟩

end TwistedSimplex

namespace SurfaceChains

/-- A chain with `f` applied to the branes of its surfaces. -/
def mapBranes : SurfaceChains (det K d α β) →ₗ[K]
    SurfaceChains (det K d (α.mapBranes f) (β.mapBranes f)) :=
  liftSections (fun e X =>
      ofSection (det K d (α.mapBranes f) (β.mapBranes f)) e (X.mapBranes f) ∘ₗ X.mapSections f)
    (fun g _ t hg => (congrArg _ (OpenClosedFamily.mapSections_map f g t)).trans (ofSection_map
      (E := det K d (α.mapBranes f) (β.mapBranes f)) (ModuliSimplex.mapBranes f g) hg _))
    fun i X _ _ => ofSection_comap_predAbove i (X.mapBranes f) _

theorem mapBranes_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    mapBranes f (surfaceChain x) = surfaceChain (TwistedSimplex.mapBranes f x) :=
  liftSections_ofSection x.1 x.2

theorem mapBranes_strips (g : BoundaryIso α.1 β.1) :
    mapBranes f (strips K d g) = strips K d (g.mapBranes f) := by
  obtain ⟨x, hx⟩ := exists_isStrip K d 0 g
  rw [← surfaceChain_eq_strips hx, mapBranes_surfaceChain]
  exact surfaceChain_eq_strips (hx.mapBranes f)

theorem mapBranes_comp (g : SurfaceChains (det K d β γ)) (h : SurfaceChains (det K d α β)) :
    mapBranes f (comp K d α β γ g h) = comp K d _ _ _ (mapBranes f g) (mapBranes f h) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (f := (comp K d α β γ).compr₂ (mapBranes f))
    (g := (comp K d (α.mapBranes f) (β.mapBranes f) (γ.mapBranes f)).compl₁₂ (mapBranes f)
      (mapBranes f)) (hom_ext fun {p _} y => hom_ext fun {q _} x => ?_) g) h
  choose z hz using fun S : Finset ℕ => (isCompatible_isComposite α β γ).1
    (y.comap (pathVertex (n := p + q) p S)) (x.comap (pathVertex q (Finset.range (p + q) \ S)))
  have h₁ := (existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1 y x z fun S _ => hz S
  have h₂ := (existsUnique_isProductMap_isComposite K d (α.mapBranes f) (β.mapBranes f)
    (γ.mapBranes f)).choose_spec.1 (TwistedSimplex.mapBranes f y) (TwistedSimplex.mapBranes f x)
      (fun S => TwistedSimplex.mapBranes f (z S)) fun S _ => by
        rw [← TwistedSimplex.mapBranes_comap, ← TwistedSimplex.mapBranes_comap]
        exact (hz S).mapBranes f
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mapBranes_surfaceChain,
    mapBranes_surfaceChain]
  refine (congrArg (mapBranes f) h₁).trans (Eq.trans ?_ h₂.symm)
  rw [map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun S _ => by rw [map_smul, mapBranes_surfaceChain])

theorem boundary_mapBranes (x : SurfaceChains (det K d α β)) :
    boundary _ (mapBranes f x) = mapBranes f (boundary _ x) := by
  refine LinearMap.congr_fun (f := boundary _ ∘ₗ mapBranes f) (g := mapBranes f ∘ₗ boundary _)
    (hom_ext fun {n _} x => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapBranes_surfaceChain, boundary_surfaceChain,
    boundary_surfaceChain]
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    rw [faceSum, faceSum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, mapBranes_surfaceChain, TwistedSimplex.mapBranes_comap]

theorem mapBranes_mem {m : ℤ} {x : SurfaceChains (det K d α β)} (hx : x ∈ ofDegree _ m) :
    mapBranes f x ∈ ofDegree _ m :=
  map_mem_of_mem_ofDegree _ _ (fun x h => by
    rw [mapBranes_surfaceChain, ← h]
    exact surfaceChain_mem _) hx

end SurfaceChains

/-- The functor of chains that a map of D-branes gives. -/
def ModuliChains.mapBranes {K : Type u} [Field K] [CharZero K] :
    ModuliChains K d L ⥤ ModuliChains K d L' where
  obj X := ⟨X.boundary.mapBranes f⟩
  map := SurfaceChains.mapBranes f
  map_id _ := SurfaceChains.mapBranes_strips f _
  map_comp g h := SurfaceChains.mapBranes_comp f h g

end StatementNotions.OpenModuli

end
