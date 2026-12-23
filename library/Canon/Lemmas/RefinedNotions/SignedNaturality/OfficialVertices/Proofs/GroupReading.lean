/-
The Floer groups over the integers of a based manifold, read in a theory of bends.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SignedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.AbsoluteSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.HatGroups
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ComplexReading
import Canon.Lemmas.StatementNotions.SignedPerturbation.TransportedSystems

/-!
# Floer groups over the integers in a theory of bends

A diagram in a based manifold, whose surface is read on a based surface, has a pair of handlebodies
there, with the Chern class of a `Spin^c` structure and the trivial class of signs.  The Floer
groups over the integers of the vertices, for systems of orientations with the absolute signs, are
read in a theory of bends when they are subobjects of the objects of these pairs, and the
isomorphisms of the steps are those of the theory: steps on one surface are identities,
diffeomorphisms act by their restrictions, and stabilisations are bends.

## Main definitions

* `RefinedNotions.SignedNaturality.officialGroup`, `RefinedNotions.SignedNaturality.officialHom`: the
  Floer groups and their isomorphisms, up to sign.
* `RefinedNotions.SignedNaturality.IsUnsignedPair`: the pair of a diagram.
* `RefinedNotions.SignedNaturality.PlainReading`: the groups, without the laws of stabilisations.
* `RefinedNotions.SignedNaturality.GroupReading`: the groups, read in a theory of bends.
-/

open CategoryTheory Set Metric FloerAnalysis FurtherTheory.FloerNaturality HeegaardFloer
open FurtherProofs.FloerNaturality BasedSurface FarFloer.ContactIndependence StatementNotions
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {F : BasedSurface}

/-- The Floer group of the hat flavour at the vertex `n` for the system `o`, up to sign. -/
abbrev officialGroup {s : X.SpinClass} (n : FloerVertex X .hat s) (o : n.diagram.Orientations) :
    SignedGroup.{0} :=
  .ofGroup (integralGroup n o)

/-- An isomorphism of Floer groups, up to sign. -/
abbrev officialHom {s : X.SpinClass} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') :
    officialGroup n o ⟶ officialGroup n' o' :=
  SignedGroup.map e.toLinearMap.toAddMonoidHom

/-- The pair `P` of handlebodies with signs is that of the diagram `D`, whose surface is read on `F`
by `d`, with the trivial class of signs. -/
structure IsUnsignedPair (s : X.SpinClass) (D : AnalyticDiagram X.orientation)
    (d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (P : SignedPair F) : Prop
    extends IsDiagramPair s D d P.chern where
  sign_eq : P.sign = signLabel P.chern.lower P.chern.upper 0

/-- The Floer groups over the integers of the vertices of a based manifold, for systems with the
absolute signs, read in a model of a theory of bends, without stabilisations. -/
structure PlainReading (s : X.SpinClass) (M : ModelTheory signedPairs SignedGroup.{0}) where
  /-- The group of a vertex in the object of its pair. -/
  hom {g : ℕ} {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) : officialGroup n o ⟶ M.obj P
  mono_hom {g : ℕ} {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) : Mono (hom ho h)
  /-- Diffeomorphisms of the surface. -/
  hom_map {g : ℕ} {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P P' : SignedPair (M.surface g)}
    (e : Diffeo (M.surface g) (M.surface g)) (h : IsUnsignedPair s n.diagram d P)
    (hP : P.move e = P') (h' : IsUnsignedPair s n.diagram (d.trans e.toDiffeomorph) P') :
    hom ho h ≫ (M.map e hP).hom = hom ho h'
  /-- Equivalent systems of orientations. -/
  signs_hom {g : ℕ} {n : FloerVertex X .hat s} {o o' : n.diagram.Orientations}
    (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o') {ε : n.diagram.Generator → ℤˣ}
    (hε : DifferBySigns o o' (n.diagram.spinGenerators s) ε)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o'}
    (he : IsInducedBySignedRelation (fun x y => x = y) ε o o' .hat n.path n.path
      (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) e.toLinearMap)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) : officialHom e ≫ hom ho' h = hom ho h
  /-- Diffeomorphisms of the manifold. -/
  diffeomorphism_hom {g : ℕ} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsTransport δ.toDiffeomorph n.diagram n.path n'.diagram n'.path k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : ∀ x, Carries k x (Φ x)) (hi : IsImageOrientation Φ n.path n'.path o o')
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = δ ∘ n.diagram.inclusion ∘ d.symm) :
    officialHom e ≫ hom ho' h' = hom ho h
  /-- Changes of the path. -/
  count_hom {g : ℕ} {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o}
    (he : IsSignedStripCount o n.path J e.toLinearMap)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) :
    officialHom (n' := { n with path := J, mem_generic := hJ }) e ≫
      hom (n := { n with path := J, mem_generic := hJ }) ho h = hom ho h
  /-- Small changes of the complex structure of the surface and of the path. -/
  unchanged_hom {g : ℕ} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    (hs : AreJoinedBySmallChanges .hat s n.path n'.path)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : IsIdentificationOver k Φ) (hi : IsTransportedImage Φ n.path n'.path o o')
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) :
    officialHom e ≫ hom ho' h' = hom ho h
  /-- Changes of the upper circles. -/
  upper_hom {g : ℕ} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedUpperMap σ o o' e.toLinearMap)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) :
    officialHom e ≫ hom ho' h' = hom ho h
  /-- Changes of the lower circles. -/
  lower_hom {g : ℕ} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedLowerMap σ o o' e.toLinearMap)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) :
    officialHom e ≫ hom ho' h' = hom ho h

/-- The Floer groups over the integers of the vertices of a based manifold, for systems with the
absolute signs, read in a model of a theory of bends. -/
structure GroupReading (s : X.SpinClass) (M : ModelTheory signedPairs SignedGroup.{0}) extends
    PlainReading s M where
  /-- Stabilisations. -/
  stabilisation_hom {g : ℕ} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
    {J' : n'.diagram.StructurePath} {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ε n'.diagram J' k) (hg : n'.diagram.genus = n.diagram.genus + 1)
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
    (hlong : IsLongNeck K ε s J') (hi : IsStabilisedOrientation K ε k o o')
    {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
    (hm : IsInducedBySignedRelation (K.AppendsCrossing ε k) 1 o o' .hat n.path J'
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m)
    {c : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
    (hc : IsSignedStripCount o' J' n'.path c) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : e.toLinearMap = c ∘ₗ m) {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface (g + 1)} {P : SignedPair (M.surface g)}
    (h : IsUnsignedPair s n.diagram d P)
    (h' : IsUnsignedPair s n'.diagram d'
      (SignedPair.bend (M.cut g) (M.dual g) (P.move (M.base g))))
    (hlower : (M.cut g).curve.range = d' '' (k '' (K.newPart ε '' range K.lowerCircle)))
    (hupper : (M.dual g).curve.range = d' '' (k '' (K.newPart ε '' range K.upperCircle)))
    (hold : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      M.base g (d x) = (M.cut g).cap.toFun (d' (k (K.oldPart ε x)))) :
    officialHom e ≫ hom ho' h' = hom ho h ≫ (M.bendIso P).hom

end RefinedNotions.SignedNaturality

end
