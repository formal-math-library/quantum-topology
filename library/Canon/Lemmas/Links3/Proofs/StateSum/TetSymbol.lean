import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedFaces
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.StateSumContraction

/-!
# The scalar symbol of a tetrahedron

When the vertices of an H-triangulation are ordered, the proof of the invariance of the state sum of
modified 6j-symbols gives each tetrahedron a number `SpineCalculus.TetComplex.tetSymbol`, for a
state and an index on each face. It is the official modified 6j-symbol
`CategoryTheory.PivotalCategoryB.TetrahedralLabelling.modifiedSixJ` of the tetrahedron at vectors of
dual bases of the faces: for edges directed from the higher end to the lower one there are dual
bases, as the official state sum `TuraevViro.HTriangulation.stateSum` asks for, at which the factor
of every tetrahedron in that sum is the scalar symbol.
-/

open CategoryTheory MonoidalCategory TuraevViro SpineCalculus PivotalCategoryB
  TetrahedralLabelling RelativeModular
open scoped Manifold

universe w₁ w v u

namespace Published3.Links.TetSymbol

section Direction

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- An order of the vertices directs every edge from its higher end to its lower one. -/
theorem exists_edgeDirection (rk : cornerSet H ↪ ℕ) : ∃ ε : H.EdgeDirection, ∀ t a b,
    ε.forward t a b = true ↔ rk (cornerVertex H t b) < rk (cornerVertex H t a) := by
  refine ⟨⟨fun t a b => decide (rk (cornerVertex H t b) < rk (cornerVertex H t a)),
    fun t a => by simp, fun t a b hab => ?_, fun f a b ha hb => ?_⟩, fun t a b => by simp⟩
  · have hne : rk (cornerVertex H t a) ≠ rk (cornerVertex H t b) := fun h =>
      hab (cornerPoint_injective H.quasiRegular t (congrArg Subtype.val (rk.injective h)))
    rcases hne.lt_or_gt with h | h <;> simp [h, h.le]
  · have hp : ∀ c, c ≠ (H.tri.side (f, false)).2 →
        cornerVertex H (H.tri.side (f, true)).1 (H.tri.perm f c) =
          cornerVertex H (H.tri.side (f, false)).1 c := fun c hc =>
      Subtype.ext (cornerPoint_perm H.quasiRegular f hc)
    simp only [hp a ha, hp b hb]

end Direction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

/-- The vectors chosen on the sides of the tetrahedra of an ordered complex, for labelled graphs
that are those of the order: they are symmetrised, span, are dual across the faces and give the
scalar symbols. -/
theorem exists_orderedVectors [DecidableEq C] (K : TetComplex) (rk : K.Vertex ↪ ℕ)
    (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
    (A : RepresentativeSystem k 𝒞 X) {Φ : K.Colouring G} (hΦ : Φ.IsAdmissible X)
    {c : K.Edge → C} (hc : c ∈ K.rankedStates rk (symbolSystem hC hb A) Φ)
    {L : K.Tet → TetrahedralLabelling C}
    (hL : K.labelling (K.topEnd rk) (K.topEnd_mem rk) c = L) :
    ∃ x : ∀ t, (Fin 4 → ℕ) → ∀ τ, (L t).multiplicitySpace τ,
      (∀ t r, (L t).IsSymmetrized (x t r)) ∧
      (∀ t r τ, x t r τ = x t (fun _ => r (τ.1 0)) τ) ∧
      (∀ t a z, (L t).IsSymmetrized z → ∃ y : ℕ → k, ∀ τ, τ.1 0 = a →
        z τ = ∑ i ∈ Finset.range (K.sideMult rk (symbolSystem hC hb A) c t a),
          y i • x t (fun _ => i) τ) ∧
      (∀ f i j, i < K.faceMult rk (symbolSystem hC hb A) c f →
        j < K.faceMult rk (symbolSystem hC hb A) c f → ∀ hflip τ hτ,
        vertexPairing (a := (K.side (f, false)).2) (IsGenericSimple k 𝒞 X) d (K.sign_perm f) hflip
          (x (K.side (f, false)).1 fun _ => i) (x (K.side (f, true)).1 fun _ => j) τ hτ =
            if i = j then 1 else 0) ∧
      ∀ r t, (L t).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (x t fun a => r (K.faceOf t a)) =
        K.tetSymbol rk (symbolSystem hC hb A) c r t := by
  subst hL
  exact ⟨K.rankedVertexFamily rk hC c, K.isSymmetrized_rankedVertexFamily rk hC c,
    fun _ _ _ => rfl, fun t a z hz => K.exists_eq_sum_rankedVertexFamily rk hC c hΦ hc t a hz,
    fun f i j hi hj _ τ hτ =>
      K.vertexPairing_rankedVertexFamily rk hC c hΦ hc f (fun _ => i) (fun _ => j) hi hj τ hτ,
    fun r t => K.modifiedSixJ_rankedVertexFamily rk hC c hc r t⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L : Set M}

/-- **Agreement.** For an H-triangulation with ordered vertices, whose edges are directed from the
higher end to the lower one, and any state of an admissible colouring, there are dual bases of the
faces at which the official modified 6j-symbol of each tetrahedron, the factor of the tetrahedron in
the official state sum, is the scalar symbol. -/
theorem exists_faceBases_modifiedSixJ_eq_tetSymbol [DecidableEq C] (H : HTriangulation M L)
    (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
    (A : RepresentativeSystem k 𝒞 X) (Φ : H.Colouring G) (hΦ : Φ.IsAdmissible X)
    {π : H.tri.Tet → Equiv.Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
    (rk : (toTetComplex H hπ).Vertex ↪ ℕ) (ε : H.EdgeDirection)
    (hε : ∀ t a b, ε.forward t a b = true → rk (cornerVertex H t b) < rk (cornerVertex H t a))
    {c : H.tri.Edge → C} (hc : c ∈ H.states Φ ε A) :
    ∃ B : H.FaceBases k 𝒞 X d c ε π, ∀ (r : ∀ f, Fin (B.dim f)) (t : H.tri.Tet),
      (H.labelling c ε t (π t)).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (fun τ =>
          B.vec (H.tri.side.symm (t, π t (τ.1 0))).1 (H.tri.side.symm (t, π t (τ.1 0))).2 (r _) t τ
            (H.tri.side.apply_symm_apply _)) =
        (toTetComplex H hπ).tetSymbol rk (symbolSystem hC hb A) c (fun f => r f) t := by
  classical
  let K := toTetComplex H hπ
  have htail : K.topEnd rk = tailVertex H ε := by
    funext e
    obtain ⟨t, a, b, hab, hf, rfl⟩ := exists_forward H ε e
    have h := forward_eq_decide H ε (t := t) hab
    rw [hf, eq_comm, decide_eq_true_eq, edgeOf_eq hab] at h
    refine (K.topEnd_eq rk ?_ (hε t a b hf).le).trans h
    exact (congrArg (vertexEnds H) (edgeOf_eq hab).symm).trans
      ((vertexEnds_edgeOf H hab).trans Sym2.eq_swap)
  have hL : K.labelling (K.topEnd rk) (K.topEnd_mem rk) c = fun t => H.labelling c ε t (π t) := by
    have h : ∀ (f : K.Edge → K.Vertex) (hf : ∀ e, f e ∈ K.ends e), f = tailVertex H ε →
        K.labelling f hf c = K.labelling (tailVertex H ε) (tailVertex_mem H ε) c := by
      rintro _ _ rfl
      rfl
    exact (h _ _ htail).trans (funext fun t => labelling_eq H ε hπ c t)
  have hc' : c ∈ K.rankedStates rk (symbolSystem hC hb A) (toColouring H Φ hπ) :=
    Fintype.mem_piFinset.2 fun e => by
      rw [htail]
      exact (mem_states_iff H ε hπ A hΦ c).1 hc e
  obtain ⟨x, hsym, hloc, hspan, hdual, hval⟩ := exists_orderedVectors K rk hC hb A
    (toColouring_isAdmissible H Φ hπ hΦ) hc' hL
  have hvec : ∀ (f : H.tri.Face) (s : Bool) (i : ℕ) (t : H.tri.Tet) (τ : alternatingGroup (Fin 4))
      (h : H.tri.side (f, s) = (t, π t (τ.1 0))),
      familyToSide f s (x (H.tri.side (f, s)).1 fun _ => i) t τ h = x t (fun _ => i) τ := by
    intro f s i t τ h
    obtain rfl : (H.tri.side (f, s)).1 = t := congrArg Prod.fst h
    rfl
  have hodd : ∀ f, Equiv.Perm.sign (gluedPositions H π f) = -1 := K.sign_perm
  refine ⟨{
    dim := K.faceMult rk (symbolSystem hC hb A) c
    vec := fun f s i => familyToSide f s (x _ fun _ => i)
    symmetrized := fun f s i => isSymmetrizedSide_familyToSide f s (hsym _ _)
    span := fun f s z hz => ?_
    dual := fun f i j t τ h => ?_ }, fun r t => ?_⟩
  · obtain ⟨y, hy⟩ := hspan (K.side (f, s)).1 (K.side (f, s)).2 _
      (isSymmetrized_sideToFamily (k := k) hz)
    rw [K.sideMult_eq_faceMult, K.faceOf_side] at hy
    refine ⟨fun i => y i, fun t τ h => ?_⟩
    obtain rfl : (H.tri.side (f, s)).1 = t := congrArg Prod.fst h
    have h2 := (congrArg Prod.snd h).symm
    have := hy τ ((Equiv.eq_symm_apply _).2 h2)
    rwa [show sideToFamily z τ = z _ τ h from dif_pos h2, Finset.sum_range] at this
  · obtain rfl : (H.tri.side (f, false)).1 = t := congrArg Prod.fst h
    have hτ : τ.1 0 = (K.side (f, false)).2 :=
      (Equiv.eq_symm_apply _).2 (congrArg Prod.snd h).symm
    have hflip := fun b hb => edgeEnd_gluedPositions (c := c) (ε := ε) (hodd f)
      (Equiv.apply_symm_apply (π (H.tri.side (f, false)).1) (H.tri.side (f, false)).2) b hb
    refine ⟨_, partnerFirstEdge (gluedPositions H π f) (hodd f) τ, Prod.ext rfl ?_, ?_, ?_,
      ends_partnerFirstEdge (hodd f) hflip τ hτ,
      (hdual f i j i.2 j.2 hflip τ hτ).trans (if_congr Fin.ext_iff.symm rfl rfl)⟩
    · have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have h2 : π _ (τ.1 0) = (H.tri.side (f, false)).2 := (congrArg Prod.snd h).symm
      simp [partnerFirstEdge, gluedPositions, Equiv.Perm.mul_def, h0, h2, H.tri.perm_apex]
    · simp [partnerFirstEdge, gluedPositions, Equiv.Perm.mul_def]
    · simp [partnerFirstEdge, gluedPositions, Equiv.Perm.mul_def]
  · exact (congrArg _ (funext fun τ => (hvec _ _ _ _ _ _).trans (hloc t _ τ).symm)).trans
      (hval (fun f => r f) t)

end Published3.Links.TetSymbol
