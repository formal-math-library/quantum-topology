/-
The capping of the exterior of a link to the result of surgery, point by point.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.TwistReparam
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TorusTube

/-!
# The capping of a surgery

A piece drilled along solid tori is capped to the manifold by filling them one after another,
with decorations found backwards.  Up to one diffeomorphism of the closed manifold of this
capping with the manifold, the piece of its cut goes in by the inclusion of the drilling and its
solid tori by the tubes, not only on homology.  For an integral surgery with coefficients `0 / 1`
this caps the exterior of the link, its tori read in the tube twisted once, such that the piece
goes in by the map of the surgery and the core loops are the reversed meridians in the homology
with its torsion, each solid torus being a tube of the link with the two circles exchanged.  The closed manifold is the manifold, and the diffeomorphism is then the
identity.

## Main results

* `SeibergWitten.TorsionSide.Comparison.exists_capping_drilling`: the capping of a drilling.
* `SeibergWitten.TorsionSide.Comparison.exists_capping_surgery`: that of a surgery.
-/

open scoped Manifold ContDiff
open Set Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

variable {K : Comparison} (T : ∀ {E M : K.Piece} (f : K.Fill E M), FillingTorus f.filling)

/-- The closed manifold of a capping is `M` by `j`, the piece of the cut going in by `d` and the
solid torus `e i` by the tube `i`. -/
private structure IsPointwise {M E : TorusManifold} {b : K.Base M} {b₀ : K.Base E} {n : ℕ}
    {T' : TorusTubes M n} (d : Drilling T' E) (c : Capping (K.piece E b₀))
    (j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (e : Fin n ≃ c.Tori) : Prop where
  closed_eq : c.closed = K.piece M b
  preserves : c.closed.manifold.orientation.Preserves M.orientation j
  heq_id : HEq ⇑j (id : M.carrier → M.carrier)
  piece : ∀ x, j ((c.cut T).incl none x) = d.incl x
  tori : ∀ i q, j ((c.cut T).incl (some (e i)) (c.torusTube T (e i) q)) = T'.tube i q

/-- One more filling. -/
private theorem exists_cons {M E E' : TorusManifold} {n : ℕ} {T' : TorusTubes M (n + 1)}
    (d : Drilling T' E) (d' : Drilling T'.tail E') {b₀ : K.Base E} {b₁ : K.Base E'}
    {b : K.Base M} {s : E'.H} {σ : ℤˣ} (h : K.IsFillComparison b₀ b₁ (d.filling d') s σ)
    {c : Capping (K.piece E' b₁)} {j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}
    {e : Fin n ≃ c.Tori} (hc : IsPointwise T (b := b) d' c j e) :
    ∃ (c₁ : Capping (K.piece E b₀))
      (j₁ : c₁.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (e₁ : Fin (n + 1) ≃ c₁.Tori),
      IsPointwise T (b := b) d c₁ j₁ e₁ := by
  let g : K.Fill (K.piece E b₀) (K.piece E' b₁) := ⟨d.filling d', s, σ, h⟩
  let e₁ : Fin (n + 1) ≃ Unit ⊕ c.Tori :=
    { toFun := Fin.cases (Sum.inl ()) fun i => Sum.inr (e i)
      invFun := Sum.elim (fun _ => 0) fun a => (e.symm a).succ
      left_inv := fun i => by induction i using Fin.cases <;> simp
      right_inv := fun a => by rcases a with a | a <;> simp }
  refine ⟨Capping.cons g c, j, e₁, hc.closed_eq, hc.preserves, hc.heq_id, fun x => ?_, fun i => ?_⟩
  · exact (hc.piece (d.step d' x)).trans (d.incl_step d' x)
  induction i using Fin.cases with
  | zero =>
    intro q
    show j ((c.cut T).incl none ((T g).incl ((T g).tube q))) = _
    rw [show (T g).incl ((T g).tube q) = d'.firstTube q from
      congrArg (fun f : C(Circle × ℂ, E'.carrier) => f q) (T g).incl_comp_tube]
    exact (hc.piece _).trans (d'.incl_firstTube q)
  | succ i => exact hc.tori i

/-- **The capping of a drilling**: the solid tori are filled one after another, and the closed
manifold is the manifold with the piece and the tori where they were. -/
theorem exists_capping_drilling (hK : K.Restricts) {M : TorusManifold} (hM : M.numEnds = 0)
    (b : K.Base M) {n : ℕ} (T' : TorusTubes M (n + 1)) {E : TorusManifold}
    [PathConnectedSpace E.carrier] (d : Drilling T' E) :
    ∃ (b₀ : K.Base E) (c : Capping (K.piece E b₀))
      (j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (e : Fin (n + 1) ≃ c.Tori),
      c.closed = K.piece M b ∧ c.closed.manifold.orientation.Preserves M.orientation j ∧
      HEq ⇑j (id : M.carrier → M.carrier) ∧
      (∀ x, j ((c.cut T).incl none x) = d.incl x) ∧
      ∀ i q, j ((c.cut T).incl (some (e i)) (c.torusTube T (e i) q)) = T'.tube i q := by
  suffices H : ∃ (b₀ : K.Base E) (c : Capping (K.piece E b₀))
      (j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (e : Fin (n + 1) ≃ c.Tori),
      IsPointwise T (b := b) d c j e by
    obtain ⟨b₀, c, j, e, h⟩ := H
    exact ⟨b₀, c, j, e, h.closed_eq, h.preserves, h.heq_id, h.piece, h.tori⟩
  induction n generalizing E with
  | zero =>
    obtain ⟨b₀, s, σ, h⟩ := hK (d.filling (Drilling.refl T'.tail)) (d.isStandard_filling _) b
    exact ⟨b₀, exists_cons T d (Drilling.refl T'.tail) h (c := Capping.nil (M := K.piece M b) hM)
      (j := Diffeomorph.refl (𝓡 3) M.carrier ∞) (e := Equiv.equivEmpty (Fin 0))
      ⟨rfl, Manifold.Orientation.Preserves.id M.orientation, HEq.rfl, fun _ => rfl, fun i => i.elim0⟩⟩
  | succ n ih =>
    have := (d.filling (Drilling.drill T'.tail)).pathConnectedSpace
    obtain ⟨b₁, c, j, e, hc⟩ := ih T'.tail (Drilling.drill T'.tail)
    obtain ⟨b₀, s, σ, h⟩ := hK (d.filling (Drilling.drill T'.tail)) (d.isStandard_filling _) b₁
    exact ⟨b₀, exists_cons T d (Drilling.drill T'.tail) h hc⟩

/-- A drilling of a piece is one of an equal piece. -/
private theorem exists_drilling_of_eq {M E E' : TorusManifold} {n : ℕ} {T' : TorusTubes M n}
    (d : Drilling T' E) (h : E' = E) : ∃ d' : Drilling T' E', HEq d'.incl d.incl := by
  subst h
  exact ⟨d, HEq.rfl⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [PathConnectedSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Link (𝓡 3) Y (n + 1)} {R : Tube L} {g : Y → M}

/-- **The capping of a surgery** with coefficients `0 / 1`, from the exterior of the link in
coordinates of the tube twisted once which respect the product: the piece goes in by the map of
the surgery, and the core loops are the reversed meridians. -/
theorem exists_capping_surgery (hK : K.Restricts)
    (hg : Manifold3.IsSurgeryMap oY R 0 1 oM g) (b : K.Base (closedPiece oM))
    (μ : Fin (n + 1) → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) :
    ∃ (φ : Fin (n + 1) → TorusDiffeomorph) (_ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
      (b₀ : K.Base ((linkPiece (R.twist fun _ => 1) oY).reparam φ))
      (c : Capping (K.piece ((linkPiece (R.twist fun _ => 1) oY).reparam φ) b₀))
      (j : c.closed.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (e : Fin (n + 1) ≃ c.Tori),
      c.closed = K.piece (closedPiece oM) b ∧
      c.closed.manifold.orientation.Preserves oM j ∧ HEq ⇑j (id : M → M) ∧
      (∀ x, j ((c.cut T).incl none x) = g x.1) ∧
      ∀ i, integralH1.map ⟨j, j.continuous⟩ (integralH1.map ((c.cut T).incl (some (e i)))
            (integralH1.map ((c.torusTube T (e i)).comp (zeroSection Circle ℂ))
              integralH1.circleGenerator)) =
          -integralH1.map (μ i) integralH1.circleGenerator ∧
        ∃ s : ℤ, ∀ t θ u : ℝ, j ((c.cut T).incl (some (e i)) (c.torusTube T (e i)
            (Circle.exp t, Real.exp (-u) • (Circle.exp θ : ℂ)))) =
          g (R i (s * t + θ, Real.exp (-u) • (Circle.exp (-t) : ℂ))) := by
  obtain ⟨L', T', φ, d, hd, hφ, hfor, hcore⟩ := exists_drilling_core_eq_neg hg
  let sh : TorusDiffeomorph := slopeDiffeomorph 1 0 1 1 (by simp)
  let φ' : Fin (n + 1) → TorusDiffeomorph := fun i => (φ i).trans sh.symm
  have hφ' : ∀ i x y, φ' i (x * y) = φ' i x * φ' i y := fun i x y => by
    show sh.symm (φ i (x * y)) = sh.symm (φ i x) * sh.symm (φ i y)
    rw [hφ, TorusDiffeomorph.symm_map_mul (slopeDiffeomorph_mul _ _ _ _ _)]
  have hE : (linkPiece (R.twist fun _ => 1) oY).reparam φ' = (linkPiece R oY).reparam φ :=
    TorusManifold.reparam_eq_of_eq (linkPiece_twist R oY _) φ φ' HEq.rfl
  obtain ⟨d', hd'⟩ := exists_drilling_of_eq d hE
  have : PathConnectedSpace ((linkPiece (R.twist fun _ => 1) oY).reparam φ').carrier :=
    pathConnectedSpace_linkPiece (R.twist fun _ => 1) oY
  obtain ⟨b₀, c, j, e, hclosed, hj, hid, hnone, htori⟩ :=
    exists_capping_drilling T hK rfl b (TorusTubes.ofTube T' oM) d'
  refine ⟨φ', hφ', b₀, c, j, e, hclosed, hj, hid, fun x => ?_, fun i => ?_⟩
  · exact ((hnone x).trans (DFunLike.congr_fun (eq_of_heq hd') x)).trans (hd x)
  · obtain ⟨s, hs⟩ := hfor i
    refine ⟨Eq.trans ?_ (hcore i (μ i) (hμ i)), s,
      fun t θ u => (htori i _).trans (hs t θ u)⟩
    refine (integralH1.map_comp_apply _ _ _).symm.trans
      ((integralH1.map_comp_apply _ _ _).symm.trans ?_)
    exact congrArg (fun f => integralH1.map f integralH1.circleGenerator)
      (ContinuousMap.ext fun z => htori i (z, 0))

end SeibergWitten.TorsionSide.Comparison

end
