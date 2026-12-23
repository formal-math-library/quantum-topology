/-
The value of a quantum trace on a corner arc of a disjoint union of triangles.
-/
import Canon.Lemmas.QuantumTrace.Unique.MissSide
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The corner value of a quantum trace on a disjoint union of triangles

The Elementary Cases of `Skein.IsQuantumTrace` give the value of a quantum trace on a vertical
arc that turns around a corner of a triangle when the triangle is the whole surface.  The State
Sum Property carries this value to a disjoint union of several triangles: the arc lies in one
triangle and misses one of its sides, so after this side is glued to a side of another triangle
the arc is cut open in one way only, both into the disjoint union and into the one triangle and
the rest, and the gluing maps of the Chekhov–Fock algebras carry corner values to corner values.

## Main results

* `Skein.StatedTangle.IsVerticalArc.exists_image_of_injOn`: the image of a vertical arc under a
  map that is an embedding near it is a vertical arc.
* `Skein.StatedTangle.IsGluing.eq_of_forall_mem_boundary`: a piece of a stated tangle none of
  whose ends lies over the glued edge is the only first piece of that tangle.
* `Surface.IdealTriangulation.Gluing.chekhovFockHom_cornerValue`,
  `Surface.IdealTriangulation.SelfGluing.chekhovFockHom_cornerValue`: the gluing maps of the
  Chekhov–Fock algebras on the corner values of a face away from the glued edges.
* `Skein.IsQuantumTrace.coe_apply_mk_of_isVerticalArc_of_injective`: on a smooth triangulated
  surface no two sides of which carry the same label, a quantum trace takes the corner value on
  every vertical arc from a side of a face to the side that follows it clockwise.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Topology

universe u v t

noncomputable section

namespace Skein

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I S'} {j : S → S'} {V : Set S}

/-- **The image of a vertical arc under a map that is an embedding near it.**  Let `j : S → S'`
be a smooth orientation preserving map which, on a set `V`, is injective, sends boundary points
to boundary points and does not join two components of the boundary.  A vertical arc of `S`
whose band lies over `V` has an image which is a vertical arc of `S'`, between the points over
the images of the two end points, at the same heights and with the same labels: its band and
its labelled ends are the images of those of the arc under `(x, t) ↦ (j x, t)`. -/
theorem StatedTangle.IsVerticalArc.exists_image_of_injOn {L : Type*} (hj : ContMDiff I I ∞ j)
    (ho : o.Preserves o' j) (hinj : InjOn j V)
    (hbd : ∀ x ∈ V, x ∈ I.boundary S → j x ∈ I.boundary S')
    (hcomp : ∀ x ∈ V, ∀ y ∈ V, x ∈ I.boundary S → y ∈ I.boundary S →
      connectedComponentIn (I.boundary S') (j x) = connectedComponentIn (I.boundary S') (j y) →
        connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y)
    {T : StatedTangle I (I.boundary S) L} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}
    (hT : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (hV : ∀ p ∈ T.1.1, p.1 ∈ V) :
    ∃ T' : StatedTangle I (I.boundary S') L,
      T'.IsVerticalArc (j p₁.1, p₁.2) (j p₂.1, p₂.2) ε₁ ε₂ ∧
        T'.1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1 ∧
          ∀ l, T'.1.2 l = Prod.map j (id : ℝ → ℝ) '' T.1.2 l := by
  obtain ⟨a, ha, hT1, hvert, hmono, hinj', rfl, rfl⟩ := hT
  have hc : (fun i : Fin 0 => Prod.map j (id : ℝ → ℝ) ∘ (i.elim0 : ℝ × ℝ → S × ℝ)) =
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S' × ℝ) := funext fun i => i.elim0
  have hB : T.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) :=
    congrArg Prod.fst hT1
  have hE : T.1.2 = bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁) :=
    congrArg Prod.snd hT1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (a (t, 0)).1 ∈ V := fun t ht => by
    refine hV _ ?_
    rw [hB, bandSystemSet_fin_zero_one]
    exact ⟨(t, 0), ⟨ht, by norm_num, by norm_num⟩, rfl⟩
  have ha' := IsTangleParam.comp_of_injOn hj ho hinj hbd hcomp ha fun p hp => hV p (hB ▸ hp)
  have hB' := TangleStack.bandSystemSet_comp (Prod.map j (id : ℝ → ℝ))
    (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) fun _ : Fin 1 => a
  rw [hc] at ha' hB'
  refine ⟨StatedTangle.ofParam ha' fun _ b => bif b then ε₂ else ε₁,
    ⟨Prod.map j (id : ℝ → ℝ) ∘ a, ha', rfl, fun t ht s hs => congrArg j (hvert t ht s hs),
      fun t ht => hmono t ht, fun t ht t' ht' e => hinj' ht ht' (hinj (hmem t ht) (hmem t' ht') e),
      rfl, rfl⟩, ?_, fun l => ?_⟩
  · rw [hB]
    exact hB'
  · rw [hE]
    exact TangleStack.bandEnds_comp (Prod.map j (id : ℝ → ℝ)) (fun _ : Fin 1 => a)
      (fun _ b => bif b then ε₂ else ε₁) l

end Image

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  {L : Type*}

/-- **A piece without ends on the glued edge is the only first piece.**  Let a stated tangle
`T` of a surface glued from two pieces be cut into the stated tangles `T₁` and `T₂`, every end of
`T₁` lying over a point that goes to the boundary of the glued surface.  Then `T₁` is the first
piece in every other way to cut `T`: its band is the preimage of the band of `T`, and the labels
of its ends are those of the ends of `T`. -/
theorem StatedTangle.IsGluing.eq_of_forall_mem_boundary {j₁ : S₁ → S} {j₂ : S₂ → S}
    {T : StatedTangle I (I.boundary S) L} {T₁ T₁' : StatedTangle I (I.boundary S₁) L}
    {T₂ T₂' : StatedTangle I (I.boundary S₂) L} (h : T.IsGluing j₁ j₂ T₁ T₂)
    (h' : T.IsGluing j₁ j₂ T₁' T₂') (hb : ∀ l, ∀ p ∈ T₁.1.2 l, j₁ p.1 ∈ I.boundary S) :
    T₁' = T₁ := by
  have hbands : T₁'.1.1 = T₁.1.1 := h'.2.1.trans h.2.1.symm
  have hb' : ∀ l, ∀ p ∈ T₁'.1.2 l, j₁ p.1 ∈ I.boundary S := by
    intro l p hp
    have hp' : p ∈ {p | ∃ l, p ∈ T₁.1.2 l} := by
      rw [T₁.iUnion_ends_eq_inter_boundary, ← hbands, ← T₁'.iUnion_ends_eq_inter_boundary]
      exact ⟨l, hp⟩
    obtain ⟨l', hl'⟩ := hp'
    exact hb l' p hl'
  refine Subtype.ext (Prod.ext hbands (funext fun l => Set.ext fun p => ⟨fun hp => ?_,
    fun hp => ?_⟩))
  · exact (h.2.2.2.1 l p (hb' l p hp)).2 ((h'.2.2.2.1 l p (hb' l p hp)).1 hp)
  · exact (h'.2.2.2.1 l p (hb l p hp)).2 ((h.2.2.2.1 l p (hb l p hp)).1 hp)

end Gluing

end Skein

namespace Surface.IdealTriangulation

open Skein

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R]

/-- The embedding of Chekhov–Fock algebras induced by a gluing sends the corner value of a face
of the first piece, at a corner neither side of which is the glued edge, to the corner value of
that face in the first factor. -/
theorem Gluing.chekhovFockHom_cornerValue (G : Gluing T₁ T₂ T) (w : Rˣ) (f : F₁) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (h₁ : T₁.side f (k + 1) ≠ G.edge₁) (h₂ : T₁.side f k ≠ G.edge₁) :
    G.chekhovFockHom w
        (IsQuantumTrace.cornerValue (R := R) w T.side (G.faceMap₁ f) k ε₁ ε₂) =
      IsQuantumTrace.cornerValue w T₁.side f k ε₁ ε₂ ⊗ₜ[R] 1 := by
  classical
  unfold IsQuantumTrace.cornerValue
  split_ifs with h
  · rw [map_zero, TensorProduct.zero_tmul]
  · have e₁ : (Pi.single (G.edgeMap₁ (T₁.side f (k + 1))) (ε₁ : ℤ) +
        Pi.single (G.edgeMap₁ (T₁.side f k)) (ε₂ : ℤ) : E → ℤ) ∘ G.edgeMap₁ =
        Pi.single (T₁.side f (k + 1)) (ε₁ : ℤ) + Pi.single (T₁.side f k) (ε₂ : ℤ) := by
      rw [← G.single_comp_edgeMap₁ (T₁.side f (k + 1)), ← G.single_comp_edgeMap₁ (T₁.side f k)]
      rfl
    have e₂ : (Pi.single (G.edgeMap₁ (T₁.side f (k + 1))) (ε₁ : ℤ) +
        Pi.single (G.edgeMap₁ (T₁.side f k)) (ε₂ : ℤ) : E → ℤ) ∘ G.edgeMap₂ = 0 := by
      have e := congrArg₂ (· + ·) (G.single_edgeMap₁_comp_edgeMap₂ h₁ (ε₁ : ℤ))
        (G.single_edgeMap₁_comp_edgeMap₂ h₂ (ε₂ : ℤ))
      rw [add_zero] at e
      exact e
    rw [G.side_faceMap₁, G.side_faceMap₁, G.chekhovFockHom_monomial, e₁, e₂,
      ChekhovFock.monomial_zero]

end Gluing

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  [Fintype F₁] [Fintype F] {E₁ E : Type t} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R]

/-- The embedding of Chekhov–Fock algebras induced by a self-gluing sends the corner value of a
face, at a corner neither side of which is one of the two glued edges, to the corner value of
the face it comes from. -/
theorem SelfGluing.chekhovFockHom_cornerValue (G : SelfGluing T₁ T) (w : Rˣ) (f : F₁)
    (k : Fin 3) (ε₁ ε₂ : ℤˣ) (h₁ : T₁.side f (k + 1) ≠ G.edge₁)
    (h₁' : T₁.side f (k + 1) ≠ G.edge₂) (h₂ : T₁.side f k ≠ G.edge₁)
    (h₂' : T₁.side f k ≠ G.edge₂) :
    G.chekhovFockHom w
        (IsQuantumTrace.cornerValue (R := R) w T.side (G.faceMap f) k ε₁ ε₂) =
      IsQuantumTrace.cornerValue w T₁.side f k ε₁ ε₂ := by
  classical
  unfold IsQuantumTrace.cornerValue
  split_ifs with h
  · rw [map_zero]
  · have e : (Pi.single (G.edgeMap (T₁.side f (k + 1))) (ε₁ : ℤ) +
        Pi.single (G.edgeMap (T₁.side f k)) (ε₂ : ℤ) : E → ℤ) ∘ G.edgeMap =
        Pi.single (T₁.side f (k + 1)) (ε₁ : ℤ) + Pi.single (T₁.side f k) (ε₂ : ℤ) := by
      rw [← G.single_comp_edgeMap h₁ h₁', ← G.single_comp_edgeMap h₂ h₂']
      rfl
    rw [G.side_faceMap, G.side_faceMap, G.chekhovFockHom_monomial, e]

end SelfGluing

end Surface.IdealTriangulation

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} [Fintype F₁] [Fintype F₂] [Fintype F]
  {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁} {lam₂ : Surface.IdealTriangulation S₂ F₂ E₂}
  {lam : Surface.IdealTriangulation S F E}

/-- **The State Sum Property for a stated tangle that is cut in one way only.**  If the stated
tangle `K` of a surface glued from two surfaces is cut into the stated tangles `K₁` and `K₂` of
the pieces and into no other pair, the embedding of the Chekhov–Fock algebras sends the value of
a quantum trace on `K` to the tensor product of its values on `K₁` and on `K₂`. -/
theorem chekhovFockHom_apply_mk_of_forall_isGluing_eq (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam)
    (hG₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hG₁' : o₁.Preserves o G.map₁)
    (hG₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hG₂' : o₂.Preserves o G.map₂)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    {K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂} (hK : StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂)
    (huniq : ∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) (L₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
      StatedTangle.IsGluing G.map₁ G.map₂ K L₁ L₂ → L₁ = K₁ ∧ L₂ = K₂) :
    G.chekhovFockHom w
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
      (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ K₁)) :
          ChekhovFock R w lam₁.side) ⊗ₜ[R]
        (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ K₂)) :
          ChekhovFock R w lam₂.side) := by
  rw [hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ hG₁' hG₂ hG₂' K K₁ K₂ hK]
  unfold stateSum
  rw [finsum_eq_single _ (K₁, K₂) fun q hq => by
    have : IsEmpty (StatedTangle.IsGluing G.map₁ G.map₂ K q.1 q.2) :=
      ⟨fun hq' => hq (Prod.ext (huniq _ _ hq').1 (huniq _ _ hq').2)⟩
    exact finsum_of_isEmpty _]
  have : Unique (StatedTangle.IsGluing G.map₁ G.map₂ K (K₁, K₂).1 (K₁, K₂).2) := uniqueProp hK
  exact finsum_unique _

end Gluing

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t} [Fintype F₁] [Fintype F]
  {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁} {lam : Surface.IdealTriangulation S F E}

/-- **The State Sum Property for a stated tangle that is cut open in one way only.**  If the
stated tangle `K` of a surface glued to itself is cut open into the stated tangle `K₁` and into
no other one, the map of the balanced Chekhov–Fock algebras sends the value of a quantum trace
on `K` to its value on `K₁`. -/
theorem balancedHom_apply_mk_of_forall_isSelfGluing_eq (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : StatedTangle.IsSelfGluing G.map K K₁)
    (huniq : ∀ L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁, StatedTangle.IsSelfGluing G.map K L₁ →
      L₁ = K₁) :
    G.balancedHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) =
      Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ K₁)) := by
  rw [hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hG' K K₁ hK]
  unfold selfStateSum
  rw [finsum_eq_single _ K₁ fun q hq => by
    have : IsEmpty (StatedTangle.IsSelfGluing G.map K q) := ⟨fun hq' => hq (huniq q hq')⟩
    exact finsum_of_isEmpty _]
  have : Unique (StatedTangle.IsSelfGluing G.map K K₁) := uniqueProp hK
  exact finsum_unique _

end SelfGluing

section Corner

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E}

/-- **The corner value on a disjoint union of triangles.**  On a smooth triangulated surface no
two sides of which carry the same label, a quantum trace sends a vertical arc which runs from
the side `k + 1` of a face `f`, where its state is `ε₁`, to the side `k` of this face, where its
state is `ε₂`, to the corner value `Skein.IsQuantumTrace.cornerValue w lam.side f k ε₁ ε₂`.
This is the first of the Elementary Cases, which `Skein.IsQuantumTrace` asks for a single
triangle only, for a surface with several faces. -/
theorem coe_apply_mk_of_isVerticalArc_of_injective (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F) (k : Fin 3)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)))
    (h₂ : p₂.1 ∈ lam.edgeSet (lam.side f k)) :
    (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
      cornerValue w lam.side f k ε₁ ε₂ := by
  classical
  have hEV : IsElementaryValue w lam f K (cornerValue w lam.side f k ε₁ ε₂) :=
    ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inl ⟨h₁, h₂, rfl⟩⟩
  by_cases hF : ∀ g, g = f
  · have : Subsingleton F := ⟨fun a b => (hF a).trans (hF b).symm⟩
    exact hTr.2.2 S o F E lam h f
      (fun a b hab => (Prod.mk.inj (hside (a₁ := (f, a)) (a₂ := (f, b)) hab)).2) K _ hEV
  simp only [not_forall] at hF
  obtain ⟨g, hgf⟩ := hF
  obtain ⟨hKf, k', hKk⟩ := hEV.exists_misses_side hside
  have hV : StatedTangle.IsVerticalArc K p₁ p₂ ε₁ ε₂ := hK
  -- the side that the arc misses is neither of the two sides of its end points
  have hk₁ : lam.side f (k + 1) ≠ lam.side f k' := fun e => hKk p₁ hV.left_mem (e ▸ h₁)
  have hk₂ : lam.side f k ≠ lam.side f k' := fun e => hKk p₂ hV.right_mem (e ▸ h₂)
  have hg₁ : lam.side f (k + 1) ≠ lam.side g 0 := fun he =>
    hgf (Prod.mk.inj (hside (a₁ := (f, k + 1)) (a₂ := (g, 0)) he)).1.symm
  have hg₂ : lam.side f k ≠ lam.side g 0 := fun he =>
    hgf (Prod.mk.inj (hside (a₁ := (f, k)) (a₂ := (g, 0)) he)).1.symm
  have : Small.{u} F := Countable.toSmall F
  have hne : lam.side f k' ≠ lam.side g 0 := fun he =>
    hgf (Prod.mk.inj (hside (a₁ := (f, k')) (a₂ := (g, 0)) he)).1.symm
  have hb₁ := isBoundaryEdge_of_injective hside (lam.side f k')
  have hb₂ := isBoundaryEdge_of_injective hside (lam.side g 0)
  have : Fact (SideLeTwo (lam.shrinkGluedSide hne)) :=
    ⟨lam.sideLeTwo_shrinkGluedSide hne hb₁ hb₂⟩
  -- the glued surface and the self-gluing onto it
  set G' := lam.shrinkGluedSelfGluing hne hb₁ hb₂ with hG'def
  have hlam' := isSmooth_shrinkGlued hne hb₁ hb₂
  have hG' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G'.map := h.contMDiff_shrinkGluedMap hne hside
  have hG'o : o.Preserves IdealRealization.orientation G'.map :=
    h.preserves_shrinkGluedMap hne hside
  -- the arc lies over the face `f` minus its side `k'`, where the gluing does nothing
  have hKV : ∀ p ∈ K.1.1, p.1 ∈ lam.faceSet f \ lam.edgeSet (lam.side f k') :=
    fun p hp => ⟨hKf p hp, hKk p hp⟩
  have hVuniq : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k'), ∀ y,
      G'.map y = G'.map x → y = x := by
    intro x hx y hyx
    rcases G'.eq_or_mem_of_map_eq hyx with e | ⟨-, hx₂⟩ | ⟨-, hx₁⟩
    · exact e
    · exact absurd hx₂ (notMem_edgeSet_of_mem_faceSet hside hgf 0 hx.1)
    · exact absurd hx₁ hx.2
  have hVne : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k'), ∀ e : E, x ∈ lam.edgeSet e →
      e ≠ lam.side f k' ∧ e ≠ lam.side g 0 := by
    intro x hx e hxe
    refine ⟨fun he => hx.2 (he ▸ hxe), fun he => ?_⟩
    exact notMem_edgeSet_of_mem_faceSet hside hgf 0 hx.1 (he ▸ hxe)
  have hVbd : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k'), x ∈ (𝓡∂ 2).boundary S →
      G'.map x ∈ (𝓡∂ 2).boundary (IdealRealization (lam.shrinkGluedSide hne)) := by
    intro x hx hxb
    obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hxb
    exact G'.map_mem_boundary he (hVne x hx e hxe).1 (hVne x hx e hxe).2 hxe
  have hVcomp : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k'),
      ∀ y ∈ lam.faceSet f \ lam.edgeSet (lam.side f k'), x ∈ (𝓡∂ 2).boundary S →
      y ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.shrinkGluedSide hne)))
          (G'.map x) =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.shrinkGluedSide hne)))
          (G'.map y) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x =
        connectedComponentIn ((𝓡∂ 2).boundary S) y := by
    intro x hx y hy hxb hyb hc
    obtain ⟨a, ha, hxa⟩ := mem_boundary_iff.1 hxb
    obtain ⟨b, hb, hyb'⟩ := mem_boundary_iff.1 hyb
    refine connectedComponentIn_boundary_eq_of_edgeSet ha hb hxa hyb'
      ((G'.isBoundaryEdge_edgeMap_iff a).2 ⟨ha, hVne x hx a hxa⟩)
      ((G'.isBoundaryEdge_edgeMap_iff b).2 ⟨hb, hVne y hy b hyb'⟩)
      (G'.image_edgeSet a ▸ mem_image_of_mem _ hxa)
      (G'.image_edgeSet b ▸ mem_image_of_mem _ hyb') (fun hab => ?_) hc
    rcases (G'.edgeMap_eq_iff a b).1 hab with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e (hVne x hx a hxa).1
    · exact absurd e (hVne x hx a hxa).2
  obtain ⟨K', hK'1, hK'2⟩ := StatedTangle.exists_image_of_injOn hG' hG'o
    (fun x hx y hy hxy => (hVuniq y hy x hxy)) hVbd hVcomp K hKV
  have hSG : StatedTangle.IsSelfGluing G'.map K' K :=
    StatedTangle.isSelfGluing_of_image G'.boundarySelfGluing hVuniq hKV hK'1 hK'2
  -- the value on the arc is the image of the value on the arc of the glued surface
  have e₁ := balancedHom_apply_mk_of_forall_isSelfGluing_eq hTr h hlam' G' hG' hG'o hSG
    fun L hL => StatedTangle.eq_of_isSelfGluing_image hVuniq hVbd hKV hK'1 hK'2 hL
  rw [← e₁, G'.coe_balancedHom]
  -- the glued surface is also the gluing of the face `f` and of the other faces
  set G := partGluing hne (· = f) hside ⟨f, rfl, k', rfl⟩ ⟨g, hgf, 0, rfl⟩ with hGdef
  have hS₁ : Subsingleton {g' : F // g' = f} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  have hpinj := part_side_injective (· = f) hside
  have hpb : ∀ e, (lam.part (· = f)).IsBoundaryEdge e := isBoundaryEdge_of_injective hpinj
  -- the piece of the arc in the face `f`: its image under the folding map
  have hc₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (foldMap hside f) := h.contMDiff_foldMap hside f
  have hc₁o : o.Preserves IdealRealization.orientation (foldMap hside f) :=
    h.preserves_foldMap hside f
  have hWinj : InjOn (foldMap hside f) (lam.faceSet f) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [foldMap_faceMap, foldMap_faceMap] at hab
    rw [((faceMap_eq_faceMap_iff_of_injective hpinj).1 hab).2]
  have hWbd : ∀ x ∈ lam.faceSet f, x ∈ (𝓡∂ 2).boundary S →
      foldMap hside f x ∈ (𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f))) := by
    rintro _ ⟨a, rfl⟩ hb
    obtain ⟨l, hl⟩ := exists_side_of_faceMap_mem_boundary hb
    rw [foldMap_faceMap]
    exact edgeSet_subset_boundary (hpb _) ((lam.part (· = f)).faceMap_mem_edgeSet hl)
  have hWcomp : ∀ x ∈ lam.faceSet f, ∀ y ∈ lam.faceSet f, x ∈ (𝓡∂ 2).boundary S →
      y ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f))))
          (foldMap hside f x) =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f))))
          (foldMap hside f y) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x =
        connectedComponentIn ((𝓡∂ 2).boundary S) y := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hxb hyb hc
    obtain ⟨l, hl⟩ := exists_side_of_faceMap_mem_boundary hxb
    obtain ⟨l', hl'⟩ := exists_side_of_faceMap_mem_boundary hyb
    rw [foldMap_faceMap, foldMap_faceMap] at hc
    refine connectedComponentIn_boundary_eq_of_edgeSet
      (isBoundaryEdge_of_injective hside _) (isBoundaryEdge_of_injective hside _)
      (lam.faceMap_mem_edgeSet hl) (lam.faceMap_mem_edgeSet hl') (hpb _) (hpb _)
      ((lam.part (· = f)).faceMap_mem_edgeSet hl) ((lam.part (· = f)).faceMap_mem_edgeSet hl')
      (fun hab => ?_) hc
    rw [← lam.part_side (· = f) ⟨f, rfl⟩ l, ← lam.part_side (· = f) ⟨f, rfl⟩ l', hab]
  obtain ⟨K₁, hV₁, hK₁1, hK₁2⟩ :=
    StatedTangle.IsVerticalArc.exists_image_of_injOn hc₁ hc₁o hWinj hWbd hWcomp hV hKf
  have hrel : ∀ x ∈ lam.faceSet f, G.map₁ (foldMap hside f x) = G'.map x := by
    rintro _ ⟨a, rfl⟩
    rw [foldMap_faceMap, G.map₁_faceMap, G'.map_faceMap]
    rfl
  have hno : ∀ x ∈ lam.faceSet f \ lam.edgeSet (lam.side f k'), ∀ z, G.map₂ z ≠ G'.map x := by
    intro x hx z hz
    obtain ⟨g', a, rfl⟩ := (lam.part fun f' => ¬ f' = f).exists_faceMap_eq z
    have hz' : G'.map (lam.faceMap g'.1 a) = G'.map x :=
      (G'.map_faceMap g'.1 a).trans ((G.map₂_faceMap g' a).symm.trans hz)
    have e := hVuniq x hx _ hz'
    obtain ⟨b, hb⟩ := hx.1
    rw [← hb] at e
    exact g'.2 ((faceMap_eq_faceMap_iff_of_injective hside).1 e).1
  have hends : ∀ l, ∀ q ∈ K.1.2 l, q ∈ K.1.1 := fun l q hq =>
    (K.ends_subset_inter_boundary l hq).1
  have hGl : StatedTangle.IsGluing G.map₁ G.map₂ K' K₁
      (StatedTangle.empty (𝓡∂ 2) _ ℤˣ) := by
    refine ⟨G.boundaryGluing, ?_, ?_, fun l p _ => ?_, fun l p _ => ?_, fun l p₁ p₂ hp _ => ?_⟩
    · ext p
      rw [hK₁1, hK'1]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, Prod.ext (hrel q.1 (hKf q hq)).symm rfl⟩
      · rintro ⟨q, hq, hqp⟩
        have e1 : G'.map q.1 = G.map₁ p.1 := congrArg Prod.fst hqp
        have e2 : q.2 = p.2 := congrArg Prod.snd hqp
        have e3 : foldMap hside f q.1 = p.1 :=
          G.isClosedEmbedding_map₁.injective ((hrel q.1 (hKf q hq)).trans e1)
        exact ⟨q, hq, Prod.ext e3 e2⟩
    · refine (eq_empty_iff_forall_notMem.2 fun p hp => ?_).symm
      rw [mem_preimage, hK'1] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      exact hno q.1 (hKV q hq) p.1 (congrArg Prod.fst hqp).symm
    · rw [hK₁2 l, hK'2 l]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, Prod.ext (hrel q.1 (hKf q (hends l q hq))).symm rfl⟩
      · rintro ⟨q, hq, hqp⟩
        have e1 : G'.map q.1 = G.map₁ p.1 := congrArg Prod.fst hqp
        have e2 : q.2 = p.2 := congrArg Prod.snd hqp
        have e3 : foldMap hside f q.1 = p.1 :=
          G.isClosedEmbedding_map₁.injective ((hrel q.1 (hKf q (hends l q hq))).trans e1)
        exact ⟨q, hq, Prod.ext e3 e2⟩
    · rw [hK'2 l]
      constructor
      · intro hp
        exact absurd hp (by simp [StatedTangle.empty])
      · rintro ⟨q, hq, hqp⟩
        exact absurd (congrArg Prod.fst hqp).symm (hno q.1 (hKV q (hends l q hq)) p.1)
    · rw [hK₁2 l]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact absurd (hp.symm.trans (hrel q.1 (hKf q (hends l q hq))))
          (hno q.1 (hKV q (hends l q hq)) p₂.1)
      · intro hp₂
        exact absurd hp₂ (by simp [StatedTangle.empty])
  -- the arc of the glued surface is cut into the arc of the face `f` and the empty tangle only
  have huniq : ∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization (lam.partSide (· = f))))
      (L₂ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization (lam.partSide fun f' => ¬ f' = f))),
      StatedTangle.IsGluing G.map₁ G.map₂ K' L₁ L₂ →
        L₁ = K₁ ∧ L₂ = StatedTangle.empty (𝓡∂ 2) _ ℤˣ := by
    intro L₁ L₂ hL
    refine ⟨hGl.eq_of_forall_mem_boundary hL fun l p hp => ?_,
      StatedTangle.eq_empty_of_fst_eq_empty ?_⟩
    · rw [hK₁2 l] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      change G.map₁ (foldMap hside f q.1) ∈ _
      rw [hrel q.1 (hKf q (hends l q hq))]
      exact hVbd q.1 (hKV q (hends l q hq)) (K.fst_mem_of_mem_ends hq)
    · rw [hL.2.2.1, ← hGl.2.2.1]
      rfl
  have e₂ := chekhovFockHom_apply_mk_of_forall_isGluing_eq hTr (lam.isSmooth_part _)
    (lam.isSmooth_part _) hlam' G (contMDiff_partMap hne _) (preserves_partMap hne _)
    (contMDiff_partMap hne _) (preserves_partMap hne _) hGl huniq
  -- the value on the arc of the face `f`, by the Elementary Cases
  obtain ⟨a₁, ha₁⟩ := hKf p₁ hV.left_mem
  obtain ⟨a₂, ha₂⟩ := hKf p₂ hV.right_mem
  have hb' : ∀ l, lam.IsBoundaryEdge (lam.side f l) := fun l =>
    isBoundaryEdge_of_injective hside _
  have e₃ := hTr.2.2 _ _ _ _ (lam.part (· = f)) (lam.isSmooth_part _) ⟨f, rfl⟩
    (fun a b hab => (Prod.mk.inj (hpinj (a₁ := (⟨f, rfl⟩, a)) (a₂ := (⟨f, rfl⟩, b)) hab)).2) K₁
    (cornerValue w (lam.part (· = f)).side ⟨f, rfl⟩ k ε₁ ε₂)
    ⟨_, _, ε₁, ε₂, k, hV₁, Or.inl ⟨by
      change foldMap hside f p₁.1 ∈ _
      rw [← ha₁, foldMap_faceMap]
      rw [← ha₁] at h₁
      exact (lam.part (· = f)).faceMap_mem_edgeSet
        ((faceMap_mem_edgeSet_iff_of_isBoundaryEdge (hb' _)).1 h₁).2, by
      change foldMap hside f p₂.1 ∈ _
      rw [← ha₂, foldMap_faceMap]
      rw [← ha₂] at h₂
      exact (lam.part (· = f)).faceMap_mem_edgeSet
        ((faceMap_mem_edgeSet_iff_of_isBoundaryEdge (hb' _)).1 h₂).2, rfl⟩⟩
  have e₄ : (Tr _ IdealRealization.orientation _ _ (lam.part fun f' => ¬ f' = f)
      (lam.isSmooth_part _) (op (CoarseStatedSkein.mk _ R _ (StatedTangle.empty (𝓡∂ 2) _ ℤˣ))) :
      ChekhovFock R w (lam.part fun f' => ¬ f' = f).side) = 1 := by
    change Subtype.val (Tr _ _ _ _ _ _ (op 1)) = 1
    rw [op_one, map_one]
    rfl
  rw [e₃, e₄] at e₂
  -- the gluing maps of the Chekhov–Fock algebras carry corner values to corner values
  have hside₁ : ∀ l, l ≠ k' → (lam.part (· = f)).side ⟨f, rfl⟩ l ≠ G.edge₁ := by
    intro l hl he
    have he' : lam.side f l = lam.side f k' :=
      (lam.part_side (· = f) ⟨f, rfl⟩ l).symm.trans (congrArg Subtype.val he)
    exact hl (Prod.mk.inj (hside (a₁ := (f, l)) (a₂ := (f, k')) he')).2
  have e₅ := G.chekhovFockHom_cornerValue (R := R) w ⟨f, rfl⟩ k ε₁ ε₂
    (hside₁ _ fun e => hk₁ (e ▸ rfl)) (hside₁ _ fun e => hk₂ (e ▸ rfl))
  have e₆ : (Tr _ IdealRealization.orientation _ _ _ hlam'
      (op (CoarseStatedSkein.mk _ R _ K')) : ChekhovFock R w _) =
      cornerValue w (lam.shrinkGlued hne hb₁ hb₂).side f k ε₁ ε₂ :=
    G.chekhovFockHom_injective w (e₂.trans e₅.symm)
  rw [e₆]
  exact G'.chekhovFockHom_cornerValue w f k ε₁ ε₂ hk₁ hg₁ hk₂ hg₂

end Corner

end IsQuantumTrace

end Skein
