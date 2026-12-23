/-
The laws of the disjoint union of spin bordisms with p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.Monoidal
import Canon.Lemmas.Supplements.SpinP1.Gluing
import Canon.Lemmas.SpinTQFT.P1.CanonicalMaps
import Canon.Lemmas.SpinTQFT.Rigid.BordismSum

/-!
# The disjoint union of spin bordisms with `p₁`-structure

The disjoint union of bordisms respects equivalence and gluing, the bordism without points is its
unit, and the exchange and the reassociation of the summands carry both structures of one disjoint
union to those of the other, over the same diffeomorphisms of the ends.

## Main results

* `Supplements.SpinP1.exists_sumComm`, `Supplements.SpinP1.exists_sumAssoc`,
  `Supplements.SpinP1.exists_sumEmpty`, `Supplements.SpinP1.exists_emptySum`: symmetry,
  associativity and the two unit laws.
* `Supplements.SpinP1.not_joined_of_isSum`: a disjoint union does not connect the summands.
* `Supplements.SpinP1.equiv_of_isSum`: disjoint unions of equivalent bordisms are equivalent.
* `Supplements.SpinP1.equiv_of_isGluing_isSum`: the interchange law.
-/

open BordismB Set Function Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

section P1

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {o : Orientation I M} {o' : Orientation I M'} {q : Orientation I N} {k : ℕ}

/-- A map that pulls a `p₁`-structure back to those of both summands pulls it back to that of the
disjoint union. -/
theorem isPullback_sum {α : P1Lift o k} {β : P1Lift o' k} {γ : P1Lift q k} {f : M ⊕ M' → N}
    (h : α.IsPullback (f ∘ Sum.inl) γ) (h' : β.IsPullback (f ∘ Sum.inr) γ) :
    (α.sum β).IsPullback f γ := by
  rintro (x | x) u
  · exact (h x u).trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        γ.toFun (f (Sum.inl x)) (u.1, L u.2)) (mfderiv_comp_inl f x))
  · exact (h' x u).trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        γ.toFun (f (Sum.inr x)) (u.1, L u.2)) (mfderiv_comp_inr f x))

/-- The disjoint union of two maps that pull `p₁`-structures back pulls back that of the disjoint
union. -/
theorem isPullback_sumMap {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I 1 N']
    {q' : Orientation I N'} {α : P1Lift o k} {β : P1Lift o' k} {γ : P1Lift q k} {δ : P1Lift q' k}
    {f : M → N} {g : M' → N'} (hf : ContMDiff I I 1 f) (hg : ContMDiff I I 1 g)
    (h : α.IsPullback f γ) (h' : β.IsPullback g δ) :
    (α.sum β).IsPullback (Sum.map f g) (γ.sum δ) := by
  have a : α.IsPullback (Sum.inl ∘ f) (γ.sum δ) :=
    isPullback_comp ContMDiff.inl hf h (P1Lift.isPullback_sum_inl γ δ)
  have b : β.IsPullback (Sum.inr ∘ g) (γ.sum δ) :=
    isPullback_comp ContMDiff.inr hg h' (P1Lift.isPullback_sum_inr γ δ)
  exact isPullback_sum a b

end P1

/-- A frame of the ends of a bordism, seen in the disjoint union with a first one. -/
theorem push_inr_mem_endFrames {M N M' N' : ClosedOrientedManifold 2} (W : BordismB M N)
    (W' : BordismB M' N') {a : OrientedFrameBundle W'.orientation} (ha : a ∈ W'.endFrames) :
    push (Orientation.preserves_inr W.orientation W'.orientation) ContMDiff.inr a ∈
      (W.sum W').endFrames :=
  ha.imp (fun ⟨p, hp⟩ => ⟨_, FurtherTheory.SpinWeight.isEndFrame_push (X := W.sum W')
    (Q := M.sum M') _ (Orientation.preserves_inr _ _) _ ContMDiff.inr
    (W'.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
    ((W.sum W').isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) (fun _ _ => rfl) hp⟩)
    fun ⟨p, hp⟩ => ⟨_, FurtherTheory.SpinWeight.isEndFrame_push (X := W.sum W')
    (Q := N.sum N') _ (Orientation.preserves_inr _ _) _ ContMDiff.inr
    (W'.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
    ((W.sum W').isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) (fun _ _ => rfl) hp⟩

/-- A map of a disjoint union that pulls a spin structure back to those of both summands pulls it
back to that of the disjoint union, relative to the frames of the ends. -/
theorem isPullback_of_summands {S T S' T' : SpinSurface} (W : SpinBordism S T)
    (W' : SpinBordism S' T') {M N : ClosedOrientedManifold 2} {Y : BordismB M N}
    {ψ : (W.toBordismB.sum W'.toBordismB).carrier → Y.carrier}
    (hψ : (W.toBordismB.sum W'.toBordismB).orientation.Preserves Y.orientation ψ)
    (hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ)
    {q : RigidSpinStructure (W.toBordismB.sum W'.toBordismB).orientation}
    {r : RigidSpinStructure Y.orientation}
    (h : W.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inl q
      W.toBordismB.endFrames)
    (h' : W'.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inr q
      W'.toBordismB.endFrames)
    (k : W.spin.IsPullback (ψ ∘ Sum.inl) r W.toBordismB.endFrames)
    (k' : W'.spin.IsPullback (ψ ∘ Sum.inr) r W'.toBordismB.endFrames) :
    q.IsPullback ψ r (W.toBordismB.sum W'.toBordismB).endFrames :=
  (W.isPullback_id_of_sum W' h h'
    (isPullback_comap_right (Orientation.preserves_inl _ _) hψ ContMDiff.inl hc k)
    (isPullback_comap_right (Orientation.preserves_inr _ _) hψ ContMDiff.inr hc k')).comp
      (Orientation.Preserves.id _) hψ hψ contMDiff_id hc
      (RigidSpinStructure.isPullback_comap hψ hc r) fun _ _ => trivial

/-- The disjoint union of two maps that pull spin structures back to those of two bordisms pulls
that of the disjoint union back to that of the disjoint union. -/
theorem spin_isPullback_sumMap {S T S' T' : SpinSurface} (W : SpinBordism S T)
    (W' : SpinBordism S' T') {M N M' N' : ClosedOrientedManifold 2} {Z : BordismB M N}
    {Z' : BordismB M' N'} {j : W.toBordismB.carrier → Z.carrier}
    {j' : W'.toBordismB.carrier → Z'.carrier}
    (hj : W.toBordismB.orientation.Preserves Z.orientation j)
    (hj' : W'.toBordismB.orientation.Preserves Z'.orientation j') (hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j)
    (hc' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j')
    {q : RigidSpinStructure (W.toBordismB.sum W'.toBordismB).orientation}
    {r : RigidSpinStructure (Z.sum Z').orientation} {p : RigidSpinStructure Z.orientation}
    {p' : RigidSpinStructure Z'.orientation} {A : Set (OrientedFrameBundle Z.orientation)}
    {A' : Set (OrientedFrameBundle Z'.orientation)}
    (h : W.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inl q
      W.toBordismB.endFrames)
    (h' : W'.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inr q
      W'.toBordismB.endFrames)
    (k : p.IsPullback (M' := (Z.sum Z').carrier) Sum.inl r A)
    (k' : p'.IsPullback (M' := (Z.sum Z').carrier) Sum.inr r A')
    (t : W.spin.IsPullback j p W.toBordismB.endFrames)
    (t' : W'.spin.IsPullback j' p' W'.toBordismB.endFrames)
    (hA : ∀ a ∈ W.toBordismB.endFrames, push hj hc a ∈ A)
    (hA' : ∀ a ∈ W'.toBordismB.endFrames, push hj' hc' a ∈ A') :
    q.IsPullback (M' := (Z.sum Z').carrier) (Sum.map j j') r
      (W.toBordismB.sum W'.toBordismB).endFrames :=
  have hl := Orientation.preserves_inl Z.orientation Z'.orientation
  have hr := Orientation.preserves_inr Z.orientation Z'.orientation
  isPullback_of_summands W W' (Y := Z.sum Z') (hj.sumMap hj') (hc.sumMap hc') h h'
    (t.comp hj hl (hl.comp hj (ContMDiff.inl.mdifferentiable one_ne_zero)
      (hc.mdifferentiable one_ne_zero)) hc ContMDiff.inl k hA)
    (t'.comp hj' hr (hr.comp hj' (ContMDiff.inr.mdifferentiable one_ne_zero)
      (hc'.mdifferentiable one_ne_zero)) hc' ContMDiff.inr k' hA')

variable {S T S' T' : SpinP1Surface} {W : SpinP1Bordism S T} {W' : SpinP1Bordism S' T'}
  {α₀ σ₀ α₁ σ₁} {X : SpinP1Bordism (S.union S' σ₀ α₀) (T.union T' σ₁ α₁)}

/-- **Symmetry**: the exchange of the summands carries a disjoint union to the one in the other
order, over the exchange of the summands of the ends. -/
theorem exists_sumComm {α₂ σ₂ α₃ σ₃} {Y : SpinP1Bordism (S'.union S σ₂ α₂) (T'.union T σ₃ α₃)}
    (h : W.IsSum W' X) (h' : W'.IsSum W Y) :
    ∃ ψ : X.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y.bordism.carrier,
      X.bordism.orientation.Preserves Y.bordism.orientation ψ ∧
      (∀ t y, ψ (X.bordism.inCollar (t, y)) =
        Y.bordism.inCollar (t, ClosedOrientedManifold.sumComm S.manifold S'.manifold y)) ∧
      (∀ t y, ψ (X.bordism.outCollar (t, y)) =
        Y.bordism.outCollar (t, ClosedOrientedManifold.sumComm T.manifold T'.manifold y)) ∧
      X.spin.IsPullback ψ Y.spin X.bordism.endFrames ∧
      X.p1Structure.IsPullback ψ Y.p1Structure := by
  obtain ⟨β, q, _, _, _, _, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := h
  obtain ⟨γ, r, _, _, _, _, ⟨hγ, hγ'⟩, ⟨hr, hr'⟩, rfl⟩ := h'
  let ψ : (W.bordism.sum W'.bordism).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (W'.bordism.sum W.bordism).carrier :=
    Diffeomorph.sumComm (𝓡∂ 3) W.bordism.carrier ∞ W'.bordism.carrier
  have hψ : (W.bordism.sum W'.bordism).orientation.Preserves
    (W'.bordism.sum W.bordism).orientation ψ := Orientation.preserves_sumSwap _ _
  refine ⟨ψ, hψ, ?_, ?_, isPullback_of_summands W.toSpinBordism W'.toSpinBordism
    (Y := W'.bordism.sum W.bordism) hψ (ψ.contMDiff.of_le (by simp)) hq hq' hr' hr, ?_⟩
  · rintro t (y | y) <;> rfl
  · rintro t (y | y) <;> rfl
  · obtain rfl := hβ.eq_sum hβ'
    exact isPullback_sum hγ' hγ

/-- **Associativity**: the reassociation of the summands carries one iterated disjoint union to the
other, over the reassociation of the summands of the ends. -/
theorem exists_sumAssoc {S'' T'' : SpinP1Surface} {W'' : SpinP1Bordism S'' T''}
    {α₂ σ₂ α₃ σ₃} {Y : SpinP1Bordism (S'.union S'' σ₂ α₂) (T'.union T'' σ₃ α₃)} {α₄ σ₄ α₅ σ₅}
    {Z : SpinP1Bordism ((S.union S' σ₀ α₀).union S'' σ₄ α₄) ((T.union T' σ₁ α₁).union T'' σ₅ α₅)}
    {α₆ σ₆ α₇ σ₇}
    {Z' : SpinP1Bordism (S.union (S'.union S'' σ₂ α₂) σ₆ α₆) (T.union (T'.union T'' σ₃ α₃) σ₇ α₇)}
    (h : W.IsSum W' X) (hY : W'.IsSum W'' Y) (hZ : X.IsSum W'' Z) (hZ' : W.IsSum Y Z') :
    ∃ ψ : Z.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Z'.bordism.carrier,
      Z.bordism.orientation.Preserves Z'.bordism.orientation ψ ∧
      (∀ t y, ψ (Z.bordism.inCollar (t, y)) = Z'.bordism.inCollar (t,
        ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold y)) ∧
      (∀ t y, ψ (Z.bordism.outCollar (t, y)) = Z'.bordism.outCollar (t,
        ClosedOrientedManifold.sumAssoc T.manifold T'.manifold T''.manifold y)) ∧
      Z.spin.IsPullback ψ Z'.spin Z.bordism.endFrames ∧
      Z.p1Structure.IsPullback ψ Z'.p1Structure := by
  obtain ⟨β, q, g₀, g₁, g₂, g₃, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := h
  obtain ⟨γ, r, k₀, k₁, k₂, k₃, ⟨hγ, hγ'⟩, ⟨hr, hr'⟩, rfl⟩ := hY
  obtain ⟨δ, u, _, _, _, _, ⟨hδ, hδ'⟩, ⟨hu, hu'⟩, rfl⟩ := hZ
  obtain ⟨ε, v, _, _, _, _, ⟨hε, hε'⟩, ⟨hv, hv'⟩, rfl⟩ := hZ'
  let X : BordismB (S.manifold.sum S'.manifold) (T.manifold.sum T'.manifold) :=
    W.bordism.sum W'.bordism
  let Y : BordismB (S'.manifold.sum S''.manifold) (T'.manifold.sum T''.manifold) :=
    W'.bordism.sum W''.bordism
  let ψ : (X.sum W''.bordism).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (W.bordism.sum Y).carrier :=
    Diffeomorph.sumAssoc (𝓡∂ 3) W.bordism.carrier ∞ W'.bordism.carrier W''.bordism.carrier
  have hψ : (X.sum W''.bordism).orientation.Preserves (W.bordism.sum Y).orientation ψ :=
    Orientation.preserves_sumAssoc _ _ _
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hl := Orientation.preserves_inl X.orientation W''.bordism.orientation
  have hr₀ := Orientation.preserves_inr W.bordism.orientation Y.orientation
  have hr₁ := Orientation.preserves_inl W'.bordism.orientation W''.bordism.orientation
  have hr₂ := Orientation.preserves_inr W'.bordism.orientation W''.bordism.orientation
  have hd {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 3) A]
      [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 3) B] :
      MDifferentiable (𝓡∂ 3) (𝓡∂ 3) (Sum.inl : A → A ⊕ B) ∧
        MDifferentiable (𝓡∂ 3) (𝓡∂ 3) (Sum.inr : B → A ⊕ B) :=
    ⟨(ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero,
      (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero⟩
  let V : SpinBordism (S.union S' σ₀ α₀).toSpinSurface (T.union T' σ₁ α₁).toSpinSurface :=
    ⟨X, q, g₂, g₃⟩
  have k₄ : q.IsPullback (ψ ∘ Sum.inl) v X.endFrames :=
    isPullback_of_summands W.toSpinBordism W'.toSpinBordism (Y := W.bordism.sum Y)
      (hψ.comp hl (hc.mdifferentiable one_ne_zero) hd.1) (hc.comp ContMDiff.inl) hq hq' hv
      (hr.comp hr₁ hr₀ (hr₀.comp hr₁ hd.2 hd.1) ContMDiff.inl ContMDiff.inr hv'
        fun _ => push_inl_mem_endFrames _ _)
  have k₅ : W''.spin.IsPullback (ψ ∘ Sum.inr) v W''.bordism.endFrames :=
    hr'.comp hr₂ hr₀ (hr₀.comp hr₂ hd.2 hd.2) ContMDiff.inr ContMDiff.inr hv'
      fun _ => push_inr_mem_endFrames _ _
  have k₆ : u.IsPullback ψ v (X.sum W''.bordism).endFrames :=
    isPullback_of_summands V W''.toSpinBordism (Y := W.bordism.sum Y) hψ hc hu hu' k₄ k₅
  refine ⟨ψ, hψ, ?_, ?_, k₆, ?_⟩
  · rintro t ((y | y) | y) <;> rfl
  · rintro t ((y | y) | y) <;> rfl
  · obtain rfl := hβ.eq_sum hβ'
    obtain rfl := hδ.eq_sum hδ'
    have e₁ : W'.p1Structure.IsPullback (M' := (W.bordism.sum Y).carrier)
        (Sum.inr ∘ (Sum.inl : W'.bordism.carrier → Y.carrier)) ε :=
      isPullback_comp (M' := Y.carrier) (N := (W.bordism.sum Y).carrier) ContMDiff.inr
        ContMDiff.inl hγ hε'
    have e₂ : W''.p1Structure.IsPullback (M' := (W.bordism.sum Y).carrier)
        (Sum.inr ∘ (Sum.inr : W''.bordism.carrier → Y.carrier)) ε :=
      isPullback_comp (M' := Y.carrier) (N := (W.bordism.sum Y).carrier) ContMDiff.inr
        ContMDiff.inr hγ' hε'
    exact isPullback_sum (isPullback_sum hε e₁) e₂

/-- **Right unit law**: dropping the bordism without points carries the disjoint union to the other
summand, over the maps that drop the empty surface. -/
theorem exists_sumEmpty {E : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    [IsEmpty E.bordism.carrier] {α₂ σ₂ α₃ σ₃}
    {Y : SpinP1Bordism (S.union SpinP1Surface.empty σ₂ α₂) (T.union SpinP1Surface.empty σ₃ α₃)}
    (h : W.IsSum E Y) :
    ∃ ψ : Y.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.bordism.carrier,
      Y.bordism.orientation.Preserves W.bordism.orientation ψ ∧
      (∀ t y, ψ (Y.bordism.inCollar (t, y)) =
        W.bordism.inCollar (t, ClosedOrientedManifold.sumEmpty S.manifold y)) ∧
      (∀ t y, ψ (Y.bordism.outCollar (t, y)) =
        W.bordism.outCollar (t, ClosedOrientedManifold.sumEmpty T.manifold y)) ∧
      Y.spin.IsPullback ψ W.spin Y.bordism.endFrames ∧
      Y.p1Structure.IsPullback ψ W.p1Structure := by
  obtain ⟨β, q, _, _, _, _, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := h
  let ψ : (W.bordism.sum E.bordism).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.bordism.carrier :=
    Diffeomorph.sumEmpty (𝓡∂ 3) W.bordism.carrier ∞
  have hψ : (W.bordism.sum E.bordism).orientation.Preserves W.bordism.orientation ψ :=
    Orientation.preserves_sumEmpty _ _
  refine ⟨ψ, hψ, ?_, ?_, isPullback_of_summands W.toSpinBordism E.toSpinBordism
    (Y := W.bordism) hψ (ψ.contMDiff.of_le (by simp)) hq hq'
    (RigidSpinStructure.isPullback_id _ _)
    ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩, ?_⟩
  · rintro t (y | y)
    · rfl
    · exact isEmptyElim (E.bordism.inCollar (t, y))
  · rintro t (y | y)
    · rfl
    · exact isEmptyElim (E.bordism.outCollar (t, y))
  · obtain rfl := hβ.eq_sum hβ'
    exact isPullback_sum (isPullback_id _) fun x => isEmptyElim x

/-- **Left unit law**: dropping the bordism without points carries the disjoint union to the other
summand, over the maps that drop the empty surface. -/
theorem exists_emptySum {E : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    [IsEmpty E.bordism.carrier] {α₂ σ₂ α₃ σ₃}
    {Y : SpinP1Bordism (SpinP1Surface.empty.union S σ₂ α₂) (SpinP1Surface.empty.union T σ₃ α₃)}
    (h : E.IsSum W Y) :
    ∃ ψ : Y.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.bordism.carrier,
      Y.bordism.orientation.Preserves W.bordism.orientation ψ ∧
      (∀ t y, ψ (Y.bordism.inCollar (t, y)) =
        W.bordism.inCollar (t, ClosedOrientedManifold.emptySum S.manifold y)) ∧
      (∀ t y, ψ (Y.bordism.outCollar (t, y)) =
        W.bordism.outCollar (t, ClosedOrientedManifold.emptySum T.manifold y)) ∧
      Y.spin.IsPullback ψ W.spin Y.bordism.endFrames ∧
      Y.p1Structure.IsPullback ψ W.p1Structure := by
  obtain ⟨β, q, _, _, _, _, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := h
  let ψ : (E.bordism.sum W.bordism).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.bordism.carrier :=
    Diffeomorph.emptySum (𝓡∂ 3) W.bordism.carrier E.bordism.carrier ∞
  have hψ : (E.bordism.sum W.bordism).orientation.Preserves W.bordism.orientation ψ :=
    Orientation.preserves_emptySum _ _
  refine ⟨ψ, hψ, ?_, ?_, isPullback_of_summands E.toSpinBordism W.toSpinBordism
    (Y := W.bordism) hψ (ψ.contMDiff.of_le (by simp)) hq hq'
    ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩
    (RigidSpinStructure.isPullback_id _ _), ?_⟩
  · rintro t (y | y)
    · exact isEmptyElim (E.bordism.inCollar (t, y))
    · rfl
  · rintro t (y | y)
    · exact isEmptyElim (E.bordism.outCollar (t, y))
    · rfl
  · obtain rfl := hβ.eq_sum hβ'
    exact isPullback_sum (fun x => isEmptyElim x) (isPullback_id _)

/-- A disjoint union connects no point of the first part of the incoming end with one of the second
part of the outgoing end. -/
theorem not_joined_of_isSum (h : W.IsSum W' X) (x : S.manifold.carrier)
    (y : T'.manifold.carrier) :
    ¬ Joined (X.bordism.inCollar (halfLineMk 0, Sum.inl x))
      (X.bordism.outCollar (halfLineMk 0, Sum.inr y)) := by
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := h
  rintro ⟨γ⟩
  have h0 : γ 0 ∈ range (Sum.inl : W.bordism.carrier → W.bordism.carrier ⊕ W'.bordism.carrier) :=
    ⟨_, γ.source.symm⟩
  obtain ⟨z, hz⟩ := ((isClopen_range_inl.preimage γ.continuous).eq_univ ⟨0, h0⟩).symm.subset
    (mem_univ 1)
  exact Sum.inl_ne_inr (hz.trans γ.target)

/-- **Disjoint unions of equivalent spin bordisms with `p₁`-structure are equivalent.** -/
theorem equiv_of_isSum {V : SpinP1Bordism S T} {V' : SpinP1Bordism S' T'}
    {Y : SpinP1Bordism (S.union S' σ₀ α₀) (T.union T' σ₁ α₁)} (h : W.IsSum W' X)
    (h' : V.IsSum V' Y) (e : W.Equiv V) (e' : W'.Equiv V') : X.Equiv Y := by
  obtain ⟨β, q, _, _, _, _, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := h
  obtain ⟨γ, r, _, _, _, _, ⟨hγ, hγ'⟩, ⟨hr, hr'⟩, rfl⟩ := h'
  obtain ⟨φ, hφ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, t, ζ, hζ, k⟩ := e
  obtain ⟨φ', hφ', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩, t', ζ', hζ', k'⟩ := e'
  let ψ : (W.bordism.sum W'.bordism).carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (V.bordism.sum V'.bordism).carrier :=
    Diffeomorph.sumCongr φ φ'
  have hψ : (W.bordism.sum W'.bordism).orientation.Preserves (V.bordism.sum V'.bordism).orientation
    ψ := hφ.sumMap hφ'
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 φ := φ.contMDiff.of_le (by simp)
  have hc' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 φ' := φ'.contMDiff.of_le (by simp)
  obtain rfl := hβ.eq_sum hβ'
  obtain rfl := hγ.eq_sum hγ'
  refine ⟨ψ, hψ, ⟨min ε ε', lt_min hε hε', ?_⟩, ⟨min δ δ', lt_min hδ hδ', ?_⟩,
    spin_isPullback_sumMap W.toSpinBordism W'.toSpinBordism hφ hφ' hc hc' hq hq' hr hr' t t'
      (fun a => push_mem_endFrames hφ hc ⟨ε, hε, hin⟩ ⟨δ, hδ, hout⟩)
      fun a => push_mem_endFrames hφ' hc' ⟨ε', hε', hin'⟩ ⟨δ', hδ', hout'⟩,
    ζ.sum ζ', hζ.sum hζ', isPullback_sumMap hc hc' k k'⟩
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hout (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))

/-- **The interchange law**: a gluing of disjoint unions is equivalent to the disjoint union of the
gluings. -/
theorem equiv_of_isGluing_isSum {U U' : SpinP1Surface} {α₂ σ₂} (h₀ : S.IsSum S' σ₀ α₀)
    (h₂ : U.IsSum U' σ₂ α₂) {V : SpinP1Bordism T U} {V' : SpinP1Bordism T' U'}
    {Y : SpinP1Bordism (T.union T' σ₁ α₁) (U.union U' σ₂ α₂)} {Z : SpinP1Bordism S U}
    {Z' : SpinP1Bordism S' U'} {A G : SpinP1Bordism (S.union S' σ₀ α₀) (U.union U' σ₂ α₂)}
    {j₁ : W.bordism.carrier → Z.bordism.carrier} {j₂ : V.bordism.carrier → Z.bordism.carrier}
    {j₁' : W'.bordism.carrier → Z'.bordism.carrier} {j₂' : V'.bordism.carrier → Z'.bordism.carrier}
    {i₁ : X.bordism.carrier → G.bordism.carrier} {i₂ : Y.bordism.carrier → G.bordism.carrier}
    (hX : W.IsSum W' X) (hY : V.IsSum V' Y) (hA : Z.IsSum Z' A) (hZ : W.IsGluing V Z j₁ j₂)
    (hZ' : W'.IsGluing V' Z' j₁' j₂') (hG : X.IsGluing Y G i₁ i₂) : G.Equiv A := by
  obtain ⟨r, k₀, k₁, hr, hr'⟩ := Z.toSpinBordism.exists_sum Z'.toSpinBordism h₀.1 h₂.1
  obtain rfl := h₀.p1Structure_eq
  obtain rfl := h₂.p1Structure_eq
  let P := Z.toP1Cobordism.sum Z'.toP1Cobordism
  let B : SpinP1Bordism (S.union S' σ₀ _) (U.union U' σ₂ _) :=
    ⟨P.bordism, P.p1Structure, P.restrict_inCollar, P.restrict_outCollar, r, k₀, k₁⟩
  have hB : Z.IsSum Z' B := ⟨_, r, _, _, k₀, k₁,
    ⟨P1Lift.isPullback_sum_inl _ _, P1Lift.isPullback_sum_inr _ _⟩,
    ⟨hr.mono (subset_univ _), hr'.mono (subset_univ _)⟩, rfl⟩
  obtain ⟨β, q, _, _, _, _, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := hX
  obtain ⟨γ, u, _, _, _, _, ⟨hγ, hγ'⟩, ⟨hu, hu'⟩, rfl⟩ := hY
  refine equiv_trans (equiv_of_isGluing (X' := B) (j₁' := Sum.map j₁ j₁') (j₂' := Sum.map j₂ j₂')
    hG ?_ (equiv_refl _) (equiv_refl _)) (equiv_of_isSum hB hA (equiv_refl Z) (equiv_refl Z'))
  obtain rfl := hβ.eq_sum hβ'
  obtain rfl := hγ.eq_sum hγ'
  obtain ⟨⟨hj, hs, hs'⟩, ζ, hζ, hp, hp'⟩ := hZ
  obtain ⟨⟨hi, ht, ht'⟩, ξ, hξ, hk, hk'⟩ := hZ'
  have c₁ := hj.contMDiff_left.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have c₂ := hj.contMDiff_right.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have c₁' := hi.contMDiff_left.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have c₂' := hi.contMDiff_right.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  exact ⟨⟨hj.sum hi, spin_isPullback_sumMap W.toSpinBordism W'.toSpinBordism hj.preserves_left
    hi.preserves_left c₁ c₁' hq hq' hr hr' hs ht (fun _ _ => trivial) fun _ _ => trivial,
    spin_isPullback_sumMap V.toSpinBordism V'.toSpinBordism hj.preserves_right hi.preserves_right
      c₂ c₂' hu hu' hr hr' hs' ht' (fun _ _ => trivial) fun _ _ => trivial⟩, ζ.sum ξ, hζ.sum hξ,
    isPullback_sumMap c₁ c₁' hp hk, isPullback_sumMap c₂ c₂' hp' hk'⟩

end Supplements.SpinP1
