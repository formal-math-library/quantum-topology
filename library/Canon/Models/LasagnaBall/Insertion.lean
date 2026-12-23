/-
A split filling of the unit ball as a radial filling with an inserted diagram.
-/
import Canon.Lasagna.Theory
import Canon.Lasagna.SkeinModule
import Canon.Models.LasagnaBall.Inclusion
import Canon.Models.LasagnaBall.Transfer
import Canon.Lemmas.Lasagna.Renumber
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames

/-!
# Split fillings of the unit ball in the skein module

If a filling of the unit ball
corresponds to the product of the output link with `[r, 1]` together with a diagram scaled by `r`,
the relation of evaluation makes its class that of the radial filling, the ball labelled by the
value of the diagram.

## Main results

* `Lasagna.IsUnitBall.degree_eq`: a filling and its diagram have the same bidegree.
* `Lasagna.IsUnitBall.mk_eq_of_split`: the class of a split filling.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function Bundle

noncomputable section

namespace Lasagna

namespace IsUnitBall

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {j : W → EuclideanSpace ℝ (Fin 4)} {bd : OrientedFramedLink (𝓡∂ 4) W} {T : SphereLink}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- A filling of the unit ball and its diagram have surfaces of the same Euler characteristic, so
the same bidegrees. -/
theorem degree_eq (hj : IsUnitBall o j) {ι : Type} [Fintype ι] {Ls : ι → SphereLink}
    {G : Filling o bd Ls} {D : Diagram Ls T}
    (h : IsImageUnder j G.ball G.surface D.ball D.surface) (d : ι → ℤ × ℤ) :
    D.surface.degree N d = G.surface.degree N d := by
  have := hj.1
  have e : G.surface.carrier ≃ₜ D.surface.carrier :=
    ((hj.contMDiff.continuous.isClosedEmbedding hj.injective).isEmbedding.homeomorphImage
      G.surface.carrier).trans (Homeomorph.setCongr h.2.1)
  simp only [Surface.degree, AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]

/-- **The class of a split filling.**  A filling of the unit ball that corresponds to the product
of the output link with `[r, 1]` and a diagram scaled by `r` has the class of the radial filling
labelled by the value of the diagram. -/
theorem mk_eq_of_split (hj : IsUnitBall o j) {L : SphereLink} {n : ℕ}
    {Ls : Fin n → SphereLink} {G : Filling o bd Ls} {D'' D' : Diagram Ls L}
    {D : Diagram (fun _ : Unit => L) L} {F : Filling o bd fun _ : Fin 1 => L} {r : ℝ}
    (hD : D.IsRadial)
    (hr : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q)
    (hF : IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface)
    (hG : IsImageUnder j G.ball G.surface D''.ball D''.surface)
    (hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D''.ball i).toFun p = r • (D'.ball i).toFun p)
    (hcarrier : D''.surface.carrier = L.cone r ∪ (fun x => r • x) '' D'.surface.carrier)
    (hframes : D''.surface.frames = L.coneFrames r ∪
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => r • x)
        (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => r • x) '' D'.surface.frames)
    (hnormal : D''.surface.normal = L.coneFraming r ∪
      tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x) '' D'.surface.normal)
    (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (Ls i) (d i)) :
    (SkeinModule.mk ⟨n, Ls, G, d, v⟩ : SkeinModule A o bd) =
      SkeinModule.mk ⟨1, fun _ => L, F, fun _ => D'.surface.degree N d,
        fun _ => A.evaluate D' d v⟩ := by
  -- the radial surface
  obtain ⟨r', hst, hr'⟩ := hD.exists_isStraight
  obtain rfl : r = r' := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0)
      ((hr (EuclideanSpace.single 0 1) (by simp)).symm.trans (hr' _ (by simp)))
    simpa using h
  have hge : D.surface.carrier ⊆ {x | r ≤ ‖x‖} := by
    obtain ⟨r₀, h0, -, hb₀, hc₀, -⟩ := hD
    obtain rfl : r = r₀ := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0)
        ((hr (EuclideanSpace.single 0 1) (by simp)).symm.trans (hb₀ _ (by simp)))
      simpa using h
    rw [hc₀]
    rintro _ ⟨p, -, t, ht, rfl⟩
    show r ≤ ‖t • (p : EuclideanSpace ℝ (Fin 4))‖
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (h0.trans_le ht.1)]
    exact ht.1
  have hDc : D.surface.carrier = L.cone r := by
    rw [← hst.carrier_inter, inter_eq_self_of_subset_left hge]
  have hDn : D.surface.normal = L.coneFraming r := by
    rw [← hst.normal_inter, inter_eq_self_of_subset_left]
    exact fun w hw => hge (D.surface.proj_mem_carrier_of_mem_normal hw)
  have hDf : D.surface.frames = L.coneFrames r := by
    rw [← hst.frames_inter, inter_eq_self_of_subset_left]
    exact fun w hw => hge (D.surface.proj_mem_carrier_of_mem_frames hw).1
  -- the ball of the radial filling
  set φ := F.ball 0
  have hφ : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, j (φ.toFun q) = r • q :=
    fun q hq => (hF.1 0 q hq).symm.trans (hr q hq)
  have hD'b : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D'.ball i).toFun p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun i p hp =>
    ball_subset_closedBall (D'.image_subset' i (mem_image_of_mem _ hp))
  have htan : ∀ w : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      w.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMap (𝓡 4) (𝓡∂ 4) φ.toFun w) =
        tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x) w := by
    rintro ⟨p, c⟩ hp
    rw [← tangentMap_comp_at (I := 𝓡 4) (⟨p, c⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (hj.contMDiff.mdifferentiableAt (by simp)) (φ.mdifferentiableAt_toFun hp)]
    have hu := uniqueMDiffOn_closedBall p hp
    have hd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (j ∘ φ.toFun) p :=
      (hj.contMDiff.mdifferentiableAt (by simp)).comp p (φ.mdifferentiableAt_toFun hp)
    have hd2 : MDifferentiableAt (𝓡 4) (𝓡 4)
        (fun x : EuclideanSpace ℝ (Fin 4) => r • x) p :=
      (differentiable_id.const_smul r p).mdifferentiableAt
    refine TotalSpace.ext (hφ p hp) (heq_of_eq ?_)
    show mfderiv (𝓡 4) (𝓡 4) (j ∘ φ.toFun) p c =
      mfderiv (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x) p c
    rw [← mfderivWithin_eq_mfderiv hu hd1, ← mfderivWithin_eq_mfderiv hu hd2]
    rw [mfderivWithin_congr (f₁ := j ∘ φ.toFun) (f := fun x => r • x) (fun q hq => hφ q hq)
      (hφ p hp)]
    rfl
  -- the two fillings of the relation
  obtain ⟨F₂, hF₂b, hF₂S⟩ := F.exists_reindex
    (L' := fun i : Option (Fin 0) => i.elim L Fin.elim0)
    (Equiv.ofUnique (Option (Fin 0)) (Fin 1)) fun i => by
      rcases i with _ | ⟨_, h⟩
      · rfl
      · omega
  obtain ⟨G₁, hG₁b, hG₁S⟩ := G.exists_reindex
    (L' := Sum.elim Ls (Fin.elim0 : Fin 0 → SphereLink)) (Equiv.sumEmpty (Fin n) (Fin 0))
    fun i => by
      rcases i with i | ⟨_, h⟩
      · rfl
      · omega
  have hφ₂ : F₂.ball none = φ := (hF₂b none).trans (congrArg F.ball (Subsingleton.elim _ _))
  have hins : IsInsertion D' F₂.ball F₂.surface G₁.ball G₁.surface := by
    refine ⟨fun i p hp => ?_, fun i => i.elim0, ?_⟩
    · rw [hG₁b, hφ₂]
      apply hj.injective
      rw [hφ _ (hD'b i p hp), ← hball i p hp]
      exact (hG.1 i p hp).symm
    · rw [hφ₂, hF₂S, hG₁S]
      refine ⟨?_, ?_, ?_⟩
      · apply hj.injective.image_injective
        rw [image_union, hG.2.1, hF.2.1, hcarrier, hDc, image_image]
        exact congrArg (L.cone r ∪ ·)
          (image_congr fun x hx => (hφ x (D'.carrier_subset' hx)).symm)
      · apply (hj.injective_tangentMap.prodMap hj.injective_tangentMap).image_injective
        rw [image_union, hG.2.2.1, hF.2.2.1, hframes, hDf, image_image]
        refine congrArg (L.coneFrames r ∪ ·) (image_congr fun w hw => ?_)
        obtain ⟨h1, h2⟩ := D'.surface.proj_mem_carrier_of_mem_frames hw
        exact Prod.ext (htan _ (D'.carrier_subset' h1)).symm (htan _ (D'.carrier_subset' h2)).symm
      · apply hj.injective_tangentMap.image_injective
        rw [image_union, hG.2.2.2, hF.2.2.2, hnormal, hDn, image_image]
        exact congrArg (L.coneFraming r ∪ ·) (image_congr fun w hw =>
          (htan _ (D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_normal hw))).symm)
  -- the relation
  letI := sumOrder (Fin n) (Fin 0)
  letI := optionOrder (Fin 0)
  have hrel : SkeinModule.mk (LabelledFilling.ofFilling (A := A) G₁ (Sum.elim d Fin.elim0)
      fun i => match i with
        | .inl k => v k
        | .inr k => k.elim0) =
      SkeinModule.mk (LabelledFilling.ofFilling (A := A) F₂
        (fun i : Option (Fin 0) => i.elim (D'.surface.degree N d) Fin.elim0)
        fun i => match i with
          | none => A.evaluate D' d v
          | some k => k.elim0) :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨n, 0, Ls, Fin.elim0, L, D', F₂, G₁,
      d, Fin.elim0, v, fun i => i.elim0, hins, by
        congr 3
        · funext i
          rcases i with i | i
          · rfl
          · exact i.elim0
        · funext i
          rcases i with _ | i
          · rfl
          · exact i.elim0⟩))
  refine ((SkeinModule.mk_eq_mk_ofFilling ⟨n, Ls, G, d, v⟩ G₁
    (Equiv.sumEmpty (Fin n) (Fin 0)).symm (fun a b hab => Sum.Lex.inl hab) (fun i => rfl) (fun i p _ => ?_) hG₁S _ _ (fun i => rfl)
    fun i => HEq.rfl).trans hrel).trans
    (SkeinModule.mk_eq_mk_ofFilling ⟨1, fun _ => L, F, fun _ => D'.surface.degree N d,
      fun _ => A.evaluate D' d v⟩ F₂ (Equiv.ofUnique (Fin 1) (Option (Fin 0)))
      (fun a b hab => absurd (Subsingleton.elim a b) hab.ne) (fun i => rfl)
      (fun i p _ => ?_) hF₂S _ _ (fun i => rfl) fun i => HEq.rfl).symm
  · rw [hG₁b, Equiv.apply_symm_apply]
  · rw [hF₂b]
    exact congrArg (fun k => (F.ball k).toFun p) (Subsingleton.elim _ _)

end IsUnitBall

end Lasagna

end
