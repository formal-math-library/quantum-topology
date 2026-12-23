import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RelabelledEnds
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MorseChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack

/-!
# The chain maps of one surface between renumbered drawings

Relabellings compose on Khovanov chains. So a surface with a movie inside has, between any
drawings of its ends, movies whose chain maps differ only by the relabellings that match the
drawings.

## Main results

* `LinkHomology.relabelChains_comp`, `LinkDiagram.Drawing.relabelChains_relabelChains`;
* `LinkCobordism.HasMovieInside.exists_movie_maps`.
-/

noncomputable section

open Set CategoryTheory

namespace Canon

open BarNatan UnorientedVirtualTangleDiagram LinkHomology

variable {R : Type*} [CommRing R] {D D' D'' : LinkDiagram}

namespace LinkHomology

/-- The chain maps of relabellings of drawn diagrams compose to that of the composite. -/
theorem relabelChains_comp {L L' L'' : Link} (V : D.Drawing L) (V' : D'.Drawing L')
    (V'' : D''.Drawing L'') {M : D.Relabelling D'} {N : D'.Relabelling D''}
    {P : D.Relabelling D''} (hc : ∀ c, P.crossing c = N.crossing (M.crossing c))
    (hk : ∀ i, P.circle i = N.circle (M.circle i)) :
    relabelChains R P = relabelChains R N ∘ₗ relabelChains R M := by
  have h := V.isPlanar_ofLinkDiagram
  have h' := V'.isPlanar_ofLinkDiagram
  have h'' := V''.isPlanar_ofLinkDiagram
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ h h' M
  obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ h' h'' N
  rw [← MovieStep.formalChains_relabel (R := R) M hφ,
    ← MovieStep.formalChains_relabel (R := R) N hψ,
    ← formalChains_comp, MovieStep.formalChains_relabel (R := R) P
      (isFormalStepMap_relabel_comp ℤ h h' h'' hc hk hφ hψ)]

end LinkHomology

/-- Relabellings that match three drawings of one link compose on chains. -/
theorem LinkDiagram.Drawing.relabelChains_relabelChains {L : Link} {V : D.Drawing L}
    {V' : D'.Drawing L} {V'' : D''.Drawing L} {M : D.Relabelling D'} {N : D'.Relabelling D''}
    {P : D.Relabelling D''} (hM : V.IsMatched V' M.crossing M.circle)
    (hN : V'.IsMatched V'' N.crossing N.circle) (hP : V.IsMatched V'' P.crossing P.circle)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    relabelChains R N (relabelChains R M v) = relabelChains R P v := by
  refine (LinearMap.congr_fun (relabelChains_comp V V' V'' (P := P) (fun c => ?_)
    fun i => ?_) v).symm
  · exact congrArg Prod.fst (V''.injective
      ((hP.1 c true).trans ((hM.1 c true).symm.trans (hN.1 _ true).symm)))
  · exact V''.freeCircle.injective
      (Subtype.ext ((hP.2 i).trans ((hM.2 i).symm.trans (hN.2 _).symm)))

/-- Relabellings that match two drawings to and from one another undo each other on chains. -/
theorem LinkDiagram.Drawing.relabelChains_relabelChains_self {L : Link} {V : D.Drawing L}
    {V' : D'.Drawing L} {M : D.Relabelling D'} {N : D'.Relabelling D}
    (hM : V.IsMatched V' M.crossing M.circle) (hN : V'.IsMatched V N.crossing N.circle)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    relabelChains R N (relabelChains R M v) = v := by
  let I : D.Relabelling D := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  rw [Drawing.relabelChains_relabelChains (P := I) hM hN
    ⟨fun _ _ => rfl, fun _ => rfl⟩]
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ V.isPlanar_ofLinkDiagram
    V.isPlanar_ofLinkDiagram I
  rw [← MovieStep.formalChains_relabel (R := R) I hφ, eq_id_of_isFormalStepMap_relabel I rfl rfl hφ,
    formalChains_id, LinearMap.id_apply]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A surface with a movie inside has, between any drawings of its ends, a movie with one chain
map read through the relabellings that match the drawings with two chosen ones. -/
theorem HasMovieInside.exists_movie_maps (h : T.HasMovieInside) (V₀ : D.Drawing L₀)
    (V₁ : D'.Drawing L₁) :
    ∃ φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
        (KhovanovGenerator D'.toUnorientedDiagram → R),
      ∀ {E E' : LinkDiagram} (W : E.Drawing L₀) (W' : E'.Drawing L₁) (f : E.Relabelling D)
        (g : D'.Relabelling E'), W.IsMatched V₀ f.crossing f.circle →
        V₁.IsMatched W' g.crossing g.circle →
          ∃ K : Movie T 0 W 1 W',
            K.IsMovieMap R (relabelChains R g ∘ₗ φ ∘ₗ relabelChains R f) := by
  obtain ⟨a, b, F, F', L, L', U, U', M, N, ha, hb, hL, hM, hN, ⟨K⟩⟩ := h.exists_planar_ends V₀ V₁
  obtain ⟨χ, hχ⟩ := K.exists_isMovieMap R
  refine ⟨relabelChains R N ∘ₗ χ ∘ₗ relabelChains R M,
    fun {E E'} W W' f g hf hg => ?_⟩
  let P : E.Relabelling F := relabellingComp (X := ⟨L₀, E, W⟩) (Y := ⟨L₀, D, V₀⟩)
    (Z := ⟨L, F, U⟩) f M
  let Q : F'.Relabelling E' := relabellingComp (X := ⟨L', F', U'⟩) (Y := ⟨L₁, D', V₁⟩)
    (Z := ⟨L₁, E', W'⟩) N g
  refine ⟨((((Movie.nil W).cons (.relabel P) ha hL
    (hM.redraw_left hf (fun _ => rfl) fun _ => rfl)).append K).cons (.relabel Q) hb T.slice_one
      (hN.redraw_right hg (fun _ => rfl) fun _ => rfl)), ?_⟩
  refine (Movie.isMovieMap_cons_iff _ _ _ _ _ _).2 ⟨χ ∘ₗ relabelChains R P, relabelChains R Q,
    (Movie.isMovieMap_append_iff _ K _).2 ⟨relabelChains R P, χ,
      (Movie.isMovieMap_single_iff (.relabel P) _ _ _ _).2 rfl, hχ, rfl⟩, rfl, ?_⟩
  rw [relabelChains_comp U' V₁ W' (P := Q) (M := N) (N := g) (fun _ => rfl) fun _ => rfl,
    relabelChains_comp W V₀ U (P := P) (M := f) (N := M) (fun _ => rfl) fun _ => rfl]
  rfl

end LinkCobordism

end Canon

end
