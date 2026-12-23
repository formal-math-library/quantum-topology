/-
Sewing on a part of a surface which is glued.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.PiecePlumbed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward

/-!
# Sewing on parts of marked surfaces

Let glueing data of a marked surface restrict to glueing data of a part.  Forms on the surfaces
which are forms of the part times one factor read off the rest are sewn as soon as the forms of the
part are, with the same factor of sewing.  The rest of a plumbed curve is the rest of the curve it
is plumbed from.

## Main results

* `FarTopology.ConformalBlocks.apply_insertPair_eq_mul`: tensors put in at two indices.
* `FarTopology.ConformalBlocks.IsPieceGlueing.label_map`: the labels of the part.
* `FarTopology.ConformalBlocks.IsPieceGlueing.isSewnAt_of_mul`: products of sewn forms are sewn.
* `FarTopology.ConformalBlocks.isExtension_restrictCurve_of_collapse`: the part left alone.
-/

open Set Filter Function Topology Metric BordismB BordismB.MarkedSurface CFT
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

section Insert

variable {ι ι₁ : Type*} [DecidableEq ι] [DecidableEq ι₁] {H : ι → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] {H₁ : ι₁ → Type*} [∀ i, AddCommGroup (H₁ i)]
  [∀ i, Module ℂ (H₁ i)]

/-- A form which on the tensors that agree with `u` off some indices is a multiple of a form of
these indices is this multiple on tensors put in at two of these indices. -/
theorem apply_insertPair_eq_mul (e : ι₁ ↪ ι) (κ : ∀ i, H (e i) ≃ₗ[ℂ] H₁ i) {i j : ι₁}
    (hij : i ≠ j) (F : (⨂[ℂ] k, H k) →ₗ[ℂ] ℂ) (f : (⨂[ℂ] k, H₁ k) →ₗ[ℂ] ℂ) (r : ℂ)
    (u : ∀ k, H k) (h : ∀ w : ∀ k, H k, (∀ k ∉ range e, w k = u k) →
      F (PiTensorProduct.tprod ℂ w) =
        f (PiTensorProduct.tprod ℂ fun k => κ k (w (e k))) * r)
    (x : H (e i) ⊗[ℂ] H (e j)) :
    F (insertPair (fun he => hij (e.injective he)) u x) =
      f (insertPair hij (fun k => κ k (u (e k)))
        (TensorProduct.map (κ i).toLinearMap (κ j).toLinearMap x)) * r := by
  induction x with
  | zero => simp
  | tmul a b =>
    simp only [insertPair, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearEquiv.coe_coe]
    refine (h _ fun k hk => ?_).trans (congrArg (fun z => f (PiTensorProduct.tprod ℂ z) * r)
      (funext fun k => ?_))
    · rw [update_of_ne (fun he => hk ⟨j, he.symm⟩), update_of_ne (fun he => hk ⟨i, he.symm⟩)]
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [update_self]
      rw [update_of_ne hkj, update_of_ne fun he => hkj (e.injective he)]
      rcases eq_or_ne k i with rfl | hki
      · simp only [update_self]
      rw [update_of_ne hki, update_of_ne fun he => hki (e.injective he)]
  | add a b ha hb => simp only [map_add, ha, hb, add_mul]

end Insert

variable {A W : MarkedSurface} {k n : ℕ}

/-- The weights at the indices of a part. -/
theorem pointWeight_map {e : A.points → W.points} {l : W.points → Weight N K}
    {l₁ : A.points → Weight N K} (hl : ∀ a, l (e a) = l₁ a) (j : Fin k → Fin n)
    (i : PointIndex A k) : pointWeight hN l (i.map e j) = pointWeight hN l₁ i := by
  rcases i with a | a
  · exact hl a
  · rfl

variable {A' W' : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier}
  {e : A.points → W.points} {p q : A.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : A.surface.carrier))}
  {g' : Module.RaySpace (TangentSpace (𝓡 2) (e p : W.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (e q : W.surface.carrier))}
  {ι' : A'.surface.carrier → W'.surface.carrier} {e' : A'.points → W'.points}
  {c : PointedCurve W n} {j : Fin k ↪ Fin n}

namespace IsPieceGlueing

variable {hι : IsPiece ι e} {hι' : IsPiece ι' e'} {G : A.Glueing p q g A'}
  {G₂ : W.Glueing (e p) (e q) g' W'}

/-- The collapse of the surface takes a marked point of the part to that of its collapse. -/
theorem collapse_point (h : IsPieceGlueing hι hι' G G₂) {y : A'.points} {x : A.points}
    (hx : G.collapse y = x) : G₂.collapse (e' y) = (e x : W.surface.carrier) := by
  rw [hι'.coe_point, h.collapse_map, hx, hι.coe_point]

/-- **The labels of the part** are those of the glueing of the part. -/
theorem label_map (h : IsPieceGlueing hι hι' G G₂) {l : W'.points → LevelLabel hN K}
    {l₁ : A'.points → LevelLabel hN K} (hl : ∀ y, l (e' y) = l₁ y) (μ : LevelLabel hN K)
    (x : A.points) : G₂.label l μ (e x) = G.label l₁ μ x := by
  rcases eq_or_ne x p with rfl | hxp
  · rw [G₂.label_left, G.label_left]
  rcases eq_or_ne x q with rfl | hxq
  · rw [G₂.label_right, G.label_right]
  have hx : (x : A.surface.carrier) ∈ ({(p : A.surface.carrier), (q : A.surface.carrier)}ᶜ :
      Set A.surface.carrier) := fun hpq => hpq.elim
    (fun he => hxp (Subtype.ext he)) fun he => hxq (Subtype.ext he)
  obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn hx
  have hy' : y ∈ A'.points := (G.mem_points_iff y).2 ⟨hy, hyx ▸ x.2⟩
  rw [G₂.label_collapse l μ (e' ⟨y, hy'⟩) (e x) (h.collapse_point hyx),
    G.label_collapse l₁ μ ⟨y, hy'⟩ x hyx, hl]

/-- **Sewing passes from the part to the surface.**  The forms on the surfaces are sewn when, at
each plumbed curve, they are the forms of the part at the restrictions times one factor, for all
tensors which agree off the part. -/
theorem isSewnAt_of_mul (h : IsPieceGlueing hι hι' G G₂) {γ : SewingFamily hN K} {f : ℂ → ℂ}
    {t : ℝ} {l : W'.points → LevelLabel hN K} {l₁ : A'.points → LevelLabel hN K}
    (hl : ∀ y, l (e' y) = l₁ y) (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j)
    {Φ₁ : FormFamily hN (labelWeight (Labeled.mk A' l₁))}
    {Ψ₁ : ∀ μ, FormFamily hN (labelWeight (Labeled.mk A (G.label l₁ μ)))}
    (H : IsSewnAt G γ f t l₁ (hι.restrictCurve c j hj) Φ₁ Ψ₁)
    {Φ : FormFamily hN (labelWeight (Labeled.mk W' l))}
    {Ψ : ∀ μ, FormFamily hN (labelWeight (Labeled.mk W (G₂.label l μ)))}
    (hmul : ∀ c'' (hc : PointedCurve.IsPlumbed G₂ c t c'') (u' : ∀ i, slModule hN
      (pointWeight hN (labelWeight (Labeled.mk W' l)) i)), ∃ r : ℂ,
      Φ n c'' (PiTensorProduct.tprod ℂ u') =
          Φ₁ k (hι'.restrictCurve c'' j (h.point_mem_range_iff hc hj))
            (PiTensorProduct.tprod ℂ fun i => moduleCast hN
              (pointWeight_map (fun y => congrArg LevelLabel.weight (hl y)) j i)
              (u' (i.map e' j))) * r ∧
        ∀ μ (w : ∀ i, slModule hN (pointWeight hN (labelWeight (Labeled.mk W (G₂.label l μ))) i)),
          (∀ (y : W'.points) (x : W.points) (hx : G₂.collapse y = x), x ∉ range e →
            moduleCast hN
              (w' := pointWeight (m := n) hN (labelWeight (Labeled.mk W' l)) (Sum.inl y))
              (congrArg LevelLabel.weight (G₂.label_collapse l μ y x hx)) (w (Sum.inl x)) =
                u' (Sum.inl y)) →
          (∀ i ∉ range j, w (Sum.inr i) = u' (Sum.inr i)) →
            Ψ μ n c (PiTensorProduct.tprod ℂ w) =
              Ψ₁ μ k (hι.restrictCurve c j hj) (PiTensorProduct.tprod ℂ fun i => moduleCast hN
                (pointWeight_map (fun x => congrArg LevelLabel.weight (h.label_map hl μ x)) j i)
                (w (i.map e j))) * r) :
    IsSewnAt G₂ γ f t l c Φ Ψ := by
  intro c'' hc u' u hu hk
  obtain ⟨r, hΦ, hΨ⟩ := hmul c'' hc u'
  have hcast : ∀ μ i, pointWeight hN (labelWeight (Labeled.mk W (G₂.label l μ))) (i.map e j) =
      pointWeight hN (labelWeight (Labeled.mk A (G.label l₁ μ))) i := fun μ =>
    pointWeight_map (fun x => congrArg LevelLabel.weight (h.label_map hl μ x)) j
  rw [hΦ]
  refine ((H _ (h.isPlumbed_restrictCurve hc hj) _
    (fun μ i => moduleCast hN (hcast μ i) (u μ (i.map e j)))
    (fun μ y x hx => ?_) fun μ i => ?_).mul_right r).congr_fun fun a => ?_
  · exact ((moduleCast_trans _ _ _).trans (moduleCast_trans _ _ _).symm).trans
      (congrArg (moduleCast hN _) (hu μ (e' y) (e x) (h.collapse_point hx)))
  · exact congrArg (moduleCast hN rfl) (hk μ (j i))
  · simp only [sewnTerm, mul_assoc]
    refine congrArg (sewingCoefficient f a.1.weight t a.2 * ·) ?_
    let := Classical.decEq (PointIndex W n)
    let := Classical.decEq (PointIndex A k)
    let e₀ : PointIndex A k ↪ PointIndex W n :=
      ⟨fun i => i.map e j, hι.injective_points.sumMap j.injective⟩
    refine (apply_insertPair_eq_mul e₀ (fun i => moduleCast hN (hcast a.1 i))
      (i := Sum.inl p) (j := Sum.inl q)
      (fun he => G.isGlueingMap.1 (Sum.inl_injective he)) (Ψ a.1 n c)
      (Ψ₁ a.1 k (hι.restrictCurve c j hj)) r (u a.1) (fun w hw => ?_) _).trans ?_
    · refine hΨ a.1 w (fun y x hx hxe => ?_) fun i hi => ?_
      · refine (congrArg (moduleCast hN _) (hw (Sum.inl x) ?_)).trans (hu a.1 y x hx)
        rintro ⟨x' | l', he⟩
        · exact hxe ⟨x', Sum.inl_injective he⟩
        · exact Sum.inr_ne_inl he
      · refine (hw (Sum.inr i) ?_).trans (hk a.1 i)
        rintro ⟨x' | l', he⟩
        · exact Sum.inl_ne_inr he
        · exact hi ⟨l', Sum.inr_injective he⟩
    · refine congrArg (fun z => Ψ₁ a.1 k _ z * r) (congrArg (insertPair _ _) ?_)
      refine (TensorProduct.map_map _ _ _ _ _).trans
        (congrArg (fun F : _ →ₗ[ℂ] _ => F (γ a.1 a.2)) (congrArg₂ TensorProduct.map
          (LinearMap.ext fun x => moduleCast_trans _ _ x)
          (LinearMap.ext fun x => moduleCast_trans _ _ x)))

end IsPieceGlueing

/-- **The part left alone.**  A part of the glued surface which the collapse carries to a part
away from the two discs has in a plumbed curve the curve it has in the curve which is plumbed. -/
theorem isExtension_restrictCurve_of_collapse {B : MarkedSurface}
    {κ : B.surface.carrier → W.surface.carrier} {eB : B.points → W.points} (hκ : IsPiece κ eB)
    {κ' : B.surface.carrier → W'.surface.carrier} {eB' : B.points → W'.points}
    (hκ' : IsPiece κ' eB') (hι : IsPiece ι e) (hdisj : ∀ x, κ x ∉ range ι)
    {G₂ : W.Glueing (e p) (e q) g' W'} (hcoll : ∀ x, G₂.collapse (κ' x) = κ x) {t : ℝ}
    {c'' : PointedCurve W' n} (hc : PointedCurve.IsPlumbed G₂ c t c'') {j : Fin k ↪ Fin n}
    (hj : ∀ i, c.point (Sum.inr i) ∈ range κ ↔ i ∈ range j)
    (hj' : ∀ i, c''.point (Sum.inr i) ∈ range κ' ↔ i ∈ range j) :
    IsExtension (Embedding.refl (Fin k)) (hκ'.restrictCurve c'' j hj')
      (hκ.restrictCurve c j hj) := by
  obtain ⟨-, δ, ρ, w, hρ, ⟨hδ, htp, htq, -⟩, hhol, -, -, -, -, -, hmark, hpts⟩ := hc
  have hout : ∀ (a : A.points) x,
      closedBall (0 : ℂ) δ ⊆ (c.insertion.coord (Sum.inl (e a))).target →
      κ x ∉ c.coordPreimage (Sum.inl (e a)) (closedBall 0 ρ) := fun a x ha hx =>
    hdisj x (hι.coordPreimage_subset_range a (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self hδ.le) ha ⟨hx.1, closedBall_subset_closedBall hρ.2.le hx.2⟩)
  refine ⟨hκ.mdifferentiable_of_comp c.complexStructure fun x => ?_, fun i => ?_⟩
  · refine MDifferentiableAt.congr_of_eventuallyEq ?_
      (Filter.Eventually.of_forall fun z => (hcoll z).symm)
    refine MDifferentiableAt.comp (M := (hκ'.restrictStructure c''.complexStructure).Curve)
      (M' := c''.complexStructure.Curve) (M'' := c.complexStructure.Curve) x (hhol _ ?_)
      (hκ'.mdifferentiable c''.complexStructure x)
    intro hx
    exact (Set.mem_of_eq_of_mem (hcoll x).symm hx).elim (hout p x htp) (hout q x htq)
  have hi : i.map id (Embedding.refl (Fin k)) = i := by cases i <;> rfl
  rw [hi]
  have hx' : κ' ((hκ'.restrictCurve c'' j hj').point i) = c''.point (i.map eB' j) :=
    hκ'.map_point hj' i
  refine ⟨hκ.isOpenEmbedding.injective ?_, ?_⟩
  · rw [hκ.map_point hj, ← hcoll, hx']
    rcases i with b | l
    · change c.point (Sum.inl (eB b)) = G₂.collapse (c''.point (Sum.inl (eB' b)))
      exact (c.point_inl _).trans ((hκ.coe_point b).trans ((hcoll b).symm.trans
        (congrArg G₂.collapse ((hκ'.coe_point b).symm.trans (c''.point_inl _).symm))))
    · exact (hpts (j l)).2.1.symm
  · rcases i with b | l
    · have hev := hmark (eB' b) (eB b) (by rw [hκ'.coe_point, hcoll, hκ.coe_point])
      rw [hκ'.coe_point] at hev
      exact ((hev.comp_tendsto (hκ'.isOpenEmbedding.continuous.tendsto _)).trans
        (.of_forall fun z => congrArg (c.coord (Sum.inl (eB b))) (hcoll z))).symm
    · have hev := (hpts (j l)).2.2
      rw [show c''.point (Sum.inr (j l)) = κ' ((hκ'.restrictCurve c'' j hj').point (.inr l)) from
        hx'.symm] at hev
      exact ((hev.comp_tendsto (hκ'.isOpenEmbedding.continuous.tendsto _)).trans
        (.of_forall fun z => congrArg (c.coord (Sum.inr (j l))) (hcoll z))).symm

end FarTopology.ConformalBlocks

end
