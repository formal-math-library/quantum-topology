/-
The product of a torus and a line glued to itself.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Port.Manifold.Cylinder
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base

/-!
# A product of a torus and a line glued to itself

A piece which is the product of a torus and a line, with an end over a ray at each side, is glued
from two copies of itself so that both inclusions are homotopic to the identity.  With the zero
decoration this is a gluing in the system of pieces decorated by their degrees, so the value of
such a piece is centred without a power of `T`.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates`

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates.exists_selfGluing`
* `SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates.exists_selfGluing_ofDegree`
* `SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates.isCentre_zero`
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- Coordinates in which a piece is the product of a torus and the line, its two ends lying over
`(a, ∞)` and over `(-∞, b)`. -/
structure CylinderCoordinates (W : TorusManifold) where
  /-- The coordinates. -/
  coord : Diffeomorph endModel (𝓡 3) (Torus × ℝ) W.carrier ∞
  /-- The two ends. -/
  ends : Fin 2 ≃ Fin W.numEnds
  /-- The coordinates of the two tori. -/
  torusMap : Fin 2 → (Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus)
  /-- The height on the two ends. -/
  height : Fin 2 → ℝ → ℝ
  contDiff_height : ∀ k, ContDiff ℝ ∞ (height k)
  deriv_height_pos : ∀ t, 0 < deriv (height 0) t
  deriv_height_neg : ∀ t, deriv (height 1) t < 0
  /-- The bottom of the upper end. -/
  upper : ℝ
  /-- The top of the lower end. -/
  lower : ℝ
  lower_lt_upper : lower < upper
  range_height_upper : range (height 0) = Ioi upper
  range_height_lower : range (height 1) = Iio lower
  torusEnd_ends : ∀ k p, W.torusEnd (ends k) p = coord (torusMap k p.1, height k p.2)

namespace CylinderCoordinates

variable {W : TorusManifold} (C : W.CylinderCoordinates)

/-- A change of height, as a map of the piece. -/
private def lift (f : C(ℝ, ℝ)) : C(W.carrier, W.carrier) :=
  ⟨fun x => C.coord ((C.coord.symm x).1, f (C.coord.symm x).2),
    C.coord.continuous.comp ((continuous_fst.comp C.coord.symm.continuous).prodMk
      (f.continuous.comp (continuous_snd.comp C.coord.symm.continuous)))⟩

private theorem lift_coord (f : C(ℝ, ℝ)) (p : Torus × ℝ) :
    C.lift f (C.coord p) = C.coord (p.1, f p.2) := by
  simp [lift]

private theorem range_lift (f : C(ℝ, ℝ)) :
    range (C.lift f) = C.coord '' {p | p.2 ∈ range f} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, mem_range_self _, rfl⟩
  · rintro ⟨⟨q, s⟩, ⟨r, hr⟩, rfl⟩
    exact ⟨C.coord (q, r), (C.lift_coord f _).trans (congrArg (fun z => C.coord (q, z)) hr)⟩

private theorem homotopic_lift (f : C(ℝ, ℝ)) :
    (C.lift f).Homotopic (ContinuousMap.id W.carrier) :=
  ⟨{ toFun := fun z => C.coord ((C.coord.symm z.2).1,
        (1 - (z.1 : ℝ)) * f (C.coord.symm z.2).2 + (z.1 : ℝ) * (C.coord.symm z.2).2)
     continuous_toFun := by
      have := C.coord.continuous
      have := C.coord.symm.continuous
      fun_prop
     map_zero_left := fun x => by simp [lift]
     map_one_left := fun x => by simp }⟩

private theorem mapH_lift (f : C(ℝ, ℝ)) : mapH (C.lift f) = AddMonoidHom.id W.H := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := W.surjective_classMap x
  rw [mapH_classMap, integralH1.map_eq_of_homotopic (C.homotopic_lift f), integralH1.map_id]
  rfl

private theorem isLocalDiffeomorph_lift {f : C(ℝ, ℝ)} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (C.lift f) := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hf.contMDiff) ?_
    rw [mfderiv_eq_fderiv, ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    exact show Function.Bijective fun u : ℝ => u * deriv f t from
      ⟨fun u v h => mul_right_cancel₀ (hf' t).ne' h,
        fun v => ⟨v / deriv f t, div_mul_cancel₀ v (hf' t).ne'⟩⟩
  intro x
  exact IsLocalDiffeomorphAt.comp (𝓡 3) W.carrier
    (IsLocalDiffeomorphAt.comp endModel (Torus × ℝ) (C.coord.symm.isLocalDiffeomorph x)
      (IsLocalDiffeomorph.prodMap (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).isLocalDiffeomorph
        hl _))
    (C.coord.isLocalDiffeomorph _)

private theorem isOpenEmbedding_lift {f : C(ℝ, ℝ)} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) : Topology.IsOpenEmbedding (C.lift f) :=
  (C.isLocalDiffeomorph_lift hf hf').isOpenEmbedding' fun x y h => by
    have h' : ((C.coord.symm x).1, f (C.coord.symm x).2) =
        ((C.coord.symm y).1, f (C.coord.symm y).2) := C.coord.injective h
    have h₁ : (C.coord.symm x).1 = (C.coord.symm y).1 := (Prod.ext_iff.1 h').1
    have h₂ : (C.coord.symm x).2 = (C.coord.symm y).2 :=
      (strictMono_of_deriv_pos hf').injective (Prod.ext_iff.1 h').2
    exact C.coord.symm.injective (Prod.ext h₁ h₂)

private theorem preserves_lift {f : C(ℝ, ℝ)} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) {U : Set ℝ} (hU : IsOpen U) {s : ℝ} (hs : s ∈ U)
    (hid : ∀ x ∈ U, f x = x) : W.orientation.Preserves W.orientation (C.lift f) := by
  have hd := C.isLocalDiffeomorph_lift hf hf'
  have hc : IsPreconnected (univ : Set W.carrier) := by
    rw [← C.coord.surjective.range_eq]
    exact isPreconnected_range C.coord.continuous
  have heq : C.lift f =ᶠ[𝓝 (C.coord (Classical.arbitrary Torus, s))] id := by
    have ho : IsOpen {x : W.carrier | (C.coord.symm x).2 ∈ U} :=
      hU.preimage (continuous_snd.comp C.coord.symm.continuous)
    filter_upwards [ho.mem_nhds (by simpa using hs)] with x hx
    show C.coord ((C.coord.symm x).1, f (C.coord.symm x).2) = x
    rw [hid _ hx, Prod.mk.eta, C.coord.apply_symm_apply]
  rw [Manifold.Orientation.preserves_iff_forall_preservesAt]
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg W.orientation W.orientation
    (n := ∞) (by simp) hc fun x _ => hd x with h | h
  · exact fun x => h x (mem_univ x)
  · exact absurd ((h _ (mem_univ _)).congr_of_eventuallyEq heq)
      (Manifold.Orientation.preservesAt_id _ _).not_neg

/-- The end of a piece glued to itself from the ends which are not glued. -/
private def keptEnds :
    {i // i ∉ range fun _ : Fin 1 => C.ends 0} ⊕ {i // i ∉ range fun _ : Fin 1 => C.ends 1} ≃
      Fin W.numEnds :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
    have h0 : ∀ i : {i // i ∉ range fun _ : Fin 1 => C.ends 0}, i.1 = C.ends 1 := fun i => by
      obtain ⟨k, hk⟩ := C.ends.surjective i.1
      fin_cases k
      · exact absurd ⟨0, hk⟩ i.2
      · exact hk.symm
    have h1 : ∀ i : {i // i ∉ range fun _ : Fin 1 => C.ends 1}, i.1 = C.ends 0 := fun i => by
      obtain ⟨k, hk⟩ := C.ends.surjective i.1
      fin_cases k
      · exact hk.symm
      · exact absurd ⟨0, hk⟩ i.2
    have hne : C.ends 0 ≠ C.ends 1 := C.ends.injective.ne (by decide)
    refine ⟨Subtype.val_injective.sumElim Subtype.val_injective fun i j h => hne
      ((h1 j).symm.trans (h.symm.trans (h0 i))), fun x => ?_⟩
    obtain ⟨k, rfl⟩ := C.ends.surjective x
    fin_cases k
    · exact ⟨Sum.inr ⟨C.ends 0, by simp⟩, rfl⟩
    · exact ⟨Sum.inl ⟨C.ends 1, by simp⟩, rfl⟩

include C in
/-- **The piece is glued from two copies of itself**, both inclusions giving the identity on
homology; the gluing is linear when the coordinates of the two tori are. -/
theorem exists_selfGluing :
    ∃ g : TorusGluing W W W, ((∀ k a b, C.torusMap k (a * b) = C.torusMap k a * C.torusMap k b) →
      g.IsLinear) ∧ g.inclH₁ = AddMonoidHom.id W.H ∧ g.inclH₂ = AddMonoidHom.id W.H := by
  have hw : ContDiff ℝ ∞ fun t => C.height 1 (-t) := (C.contDiff_height 1).comp contDiff_id.neg
  have hw' : ∀ t, 0 < deriv (fun t => C.height 1 (-t)) t := fun t => by
    rw [deriv_comp_neg]
    linarith [C.deriv_height_neg (-t)]
  have hwr : range (fun t => C.height 1 (-t)) = Iio C.lower := by
    rw [← C.range_height_lower]
    exact neg_surjective.range_comp (C.height 1)
  obtain ⟨i, j, hi, hi', hj, hj', hiid, hjid, hij, hcover, hmeet⟩ :=
    Real.exists_lineGluing C.lower_lt_upper (C.contDiff_height 0) C.deriv_height_pos
      C.range_height_upper hw hw' hwr
  let f₁ : C(ℝ, ℝ) := ⟨i, hi.continuous⟩
  let f₂ : C(ℝ, ℝ) := ⟨j, hj.continuous⟩
  have hother : ∀ {k : Fin 2} (f : C(ℝ, ℝ)), (∀ x ∈ range (C.height k), f x = x) →
      ∀ p, C.lift f (W.torusEnd (C.ends k) p) = W.torusEnd (C.ends k) p := fun {k} f h p => by
    rw [C.torusEnd_ends, lift_coord, h _ (mem_range_self _)]
  refine ⟨{
    incl₁ := C.lift f₁
    incl₂ := C.lift f₂
    isOpenEmbedding_incl₁ := C.isOpenEmbedding_lift hi hi'
    isOpenEmbedding_incl₂ := C.isOpenEmbedding_lift hj hj'
    isLocalDiffeomorph_incl₁ := C.isLocalDiffeomorph_lift hi hi'
    isLocalDiffeomorph_incl₂ := C.isLocalDiffeomorph_lift hj hj'
    preserves_incl₁ :=
      C.preserves_lift hi hi' isOpen_Iio (s := C.lower - 1) (by simp) fun x hx => hiid x hx
    preserves_incl₂ :=
      C.preserves_lift hj hj' isOpen_Ioi (s := C.upper + 1) (by simp) fun x hx => hjid x hx
    numSeams := 1
    slot₁ := ⟨fun _ => C.ends 0, Function.injective_of_subsingleton _⟩
    slot₂ := ⟨fun _ => C.ends 1, Function.injective_of_subsingleton _⟩
    seamMap := fun _ => (C.torusMap 0).trans (C.torusMap 1).symm
    incl_seam := fun _ q t => by
      show C.lift f₁ (W.torusEnd (C.ends 0) (q, t)) =
        C.lift f₂ (W.torusEnd (C.ends 1) (((C.torusMap 0).trans (C.torusMap 1).symm) q, -t))
      rw [C.torusEnd_ends, C.torusEnd_ends, lift_coord, lift_coord]
      refine congrArg C.coord (Prod.ext ?_ (hij t))
      exact ((C.torusMap 1).apply_symm_apply _).symm
    range_union := by
      rw [range_lift, range_lift, ← image_union, show {p : Torus × ℝ | p.2 ∈ range f₁} ∪
        {p | p.2 ∈ range f₂} = univ from eq_univ_of_forall fun p => hcover.ge (mem_univ p.2),
        image_univ]
      exact C.coord.surjective.range_eq
    range_inter := by
      show _ = ⋃ _ : Fin 1, C.lift f₁ '' range (W.torusEnd (C.ends 0))
      rw [range_lift, range_lift, ← image_inter (f := ⇑C.coord) C.coord.injective, iUnion_const]
      show C.coord '' ({p : Torus × ℝ | p.2 ∈ range i} ∩ {p | p.2 ∈ range j}) =
        C.lift f₁ '' range (W.torusEnd (C.ends 0))
      ext x
      constructor
      · rintro ⟨⟨q, s⟩, hs, rfl⟩
        obtain ⟨r, hr, rfl⟩ := hmeet.le hs
        obtain ⟨t, rfl⟩ := C.range_height_upper.ge hr
        refine ⟨_, ⟨((C.torusMap 0).symm q, t), rfl⟩, ?_⟩
        rw [C.torusEnd_ends, lift_coord, (C.torusMap 0).apply_symm_apply]
        rfl
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        rw [C.torusEnd_ends, lift_coord]
        exact mem_image_of_mem _
          (hmeet.ge (mem_image_of_mem i (C.range_height_upper.le (mem_range_self _))))
    endEquiv := C.keptEnds
    incl₁_torusEnd := fun k p => by
      obtain ⟨l, hl⟩ := C.ends.surjective k.1
      fin_cases l
      · exact absurd ⟨0, hl⟩ k.2
      · show C.lift f₁ (W.torusEnd k.1 p) = W.torusEnd k.1 p
        rw [← hl]
        exact hother f₁ (fun x hx => hiid x (C.range_height_lower.le hx)) p
    incl₂_torusEnd := fun k p => by
      obtain ⟨l, hl⟩ := C.ends.surjective k.1
      fin_cases l
      · show C.lift f₂ (W.torusEnd k.1 p) = W.torusEnd k.1 p
        rw [← hl]
        exact hother f₂ (fun x hx => hjid x (C.range_height_upper.le hx)) p
      · exact absurd ⟨0, hl⟩ k.2 }, fun hlin _ a b => ?_, C.mapH_lift f₁, C.mapH_lift f₂⟩
  show (C.torusMap 1).symm (C.torusMap 0 (a * b)) =
    (C.torusMap 1).symm (C.torusMap 0 a) * (C.torusMap 1).symm (C.torusMap 0 b)
  refine (C.torusMap 1).injective ?_
  show C.torusMap 1 ((C.torusMap 1).symm (C.torusMap 0 (a * b))) =
    C.torusMap 1 ((C.torusMap 1).symm (C.torusMap 0 a) * (C.torusMap 1).symm (C.torusMap 0 b))
  simp only [hlin 1, Diffeomorph.apply_symm_apply, hlin 0]

include C in
/-- With the zero decoration, when that is a centre, the piece glues to itself in the system of
pieces decorated by their degrees, with any sign which compares the gluing. -/
theorem exists_selfGluing_ofDegree
    (fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop)
    (glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop)
    (hlin : ∀ k a b, C.torusMap k (a * b) = C.torusMap k a * C.torusMap k b)
    (hsign : ∀ g : TorusGluing W W W, g.IsLinear → ∃ σ, glueSign g σ)
    (hcon : ConnectedSpace W.carrier) (hcentre : W.IsCentre 0) :
    ∃ g : (Comparison.ofDegree fillSign glueSign).Glue ⟨W, ⟨0, hcon, hcentre⟩⟩
        ⟨W, ⟨0, hcon, hcentre⟩⟩ ⟨W, ⟨0, hcon, hcentre⟩⟩,
      g.gluing.inclH₁ = AddMonoidHom.id W.H ∧ g.gluing.inclH₂ = AddMonoidHom.id W.H := by
  obtain ⟨g, hg, h₁, h₂⟩ := C.exists_selfGluing
  obtain ⟨σ, hσ⟩ := hsign g (hg hlin)
  exact ⟨⟨g, 0, σ, by simp, hσ⟩, h₁, h₂⟩

include C in
/-- The zero class is a centre, if the piece has one, centres differ by even classes and the
gluing of the piece to itself carries centres to centres. -/
theorem isCentre_zero (hlin : ∀ k a b, C.torusMap k (a * b) = C.torusMap k a * C.torusMap k b)
    {m : W.H} (hm : W.IsCentre m)
    (heven : ∀ m' m'' : W.H, W.IsCentre m' → W.IsCentre m'' → ∃ s : W.H, m'' = m' + 2 • s)
    (hglue : ∀ g : TorusGluing W W W, g.IsLinear → W.IsCentre (g.inclH₁ m + g.inclH₂ m)) :
    W.IsCentre 0 := by
  obtain ⟨g, hg, h₁, h₂⟩ := C.exists_selfGluing
  have hmm : W.IsCentre (g.inclH₁ m + g.inclH₂ m) := hglue g (hg hlin)
  rw [h₁, h₂] at hmm
  obtain ⟨s, hs⟩ := heven m _ hm hmm
  obtain rfl : m = 2 • s := add_left_cancel hs
  intro n b d u hu j
  obtain ⟨k, hk⟩ := hm b d u hu j
  refine ⟨b.coord j s + k, ?_⟩
  rw [hk, map_nsmul, map_zero]
  push_cast [nsmul_eq_mul]
  ring

end CylinderCoordinates

end SeibergWitten.TorsionSide.TorusManifold

end
