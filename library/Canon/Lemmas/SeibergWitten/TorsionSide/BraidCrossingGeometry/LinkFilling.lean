/-
Fillings of one component of a link complement.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Filling

/-!
# Filling a component of a link complement

A map of three-manifolds carrying the complement of a link onto that of a link with one component
more, the tubes of the components onto tubes and the punctured tube of the last component onto
that of a knot, is a filling of the end at that component: the solid torus is that of the knot.

## Main definitions

* `SeibergWitten.TorsionSide.solidMap`: a solid torus over the circle.
* `SeibergWitten.TorsionSide.linkFilling`: the filling.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- The solid torus of a component over the circle. -/
def solidMap (T : Tube L) (i : Fin n) (p : Circle × ℂ) : M :=
  T i (Complex.arg (p.1 : ℂ), p.2)

/-- The solid torus of a component through the angle. -/
theorem solidMap_exp (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    solidMap T i (Circle.exp t, w) = T i (t, w) := by
  refine T.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  exact ⟨m, by linarith⟩

theorem solidMap_injective (T : Tube L) (i : Fin n) : Function.Injective (solidMap T i) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  obtain ⟨-, hw, m, hm⟩ := T.injective h
  refine Prod.ext ?_ hw
  rw [← Circle.exp_arg z, ← Circle.exp_arg z']
  exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩

theorem range_solidMap (T : Tube L) (i : Fin n) : range (solidMap T i) = range (T i) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨⟨t, w⟩, rfl⟩
    exact ⟨(Circle.exp t, w), solidMap_exp T i t w⟩

theorem image_solidMap_ne_zero (T : Tube L) (i : Fin n) :
    solidMap T i '' {p | p.2 ≠ 0} = T i '' {p | p.2 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩
  · rintro ⟨⟨t, w⟩, hw, rfl⟩
    exact ⟨(Circle.exp t, w), hw, solidMap_exp T i t w⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- A solid torus is smooth, as is its inverse. -/
theorem isLocalDiffeomorph_solidMap (T : Tube L) (i : Fin n) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (solidMap T i) := by
  rintro ⟨z, w⟩
  obtain ⟨t, rfl⟩ := (⟨Complex.arg z, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
    (j := Prod.map Circle.exp (id : ℂ → ℂ)) (w := (t, w))
    ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _) ?_
  rw [← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod]
  rw [show solidMap T i ∘ Prod.map Circle.exp (id : ℂ → ℂ) = T i from
    funext fun p => solidMap_exp T i p.1 p.2]
  exact T.isLocalDiffeomorphAt_self i _

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
  [CompactSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {m : ℕ} {L' : Link (𝓡 3) M' m} {K : Link (𝓡 3) M' 1} [T2Space M] [SecondCountableTopology M]
  [CompactSpace M]

/-- **Filling a component of a link complement.** -/
def linkFilling (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) (T' : Tube L')
    (o' : Manifold.Orientation (𝓡 3) M') (τ : Tube K) (F : M → M') (k : Fin n)
    (e : {i // i ≠ k} ≃ Fin m) (hinj : InjOn F L.complement)
    (hloc : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x)
    (hor : ∀ x ∈ L.complement, o.PreservesAt o' F x)
    (himg : F '' L.complement = (L'.complement : Set M') \ K.carrier)
    (hτ : range (τ 0) ⊆ L'.complement)
    (hend : ∀ (i : {i // i ≠ k}) (p : ℝ × ℂ), p.2 ≠ 0 → F (T i.1 p) = T' (e i) p)
    (hslot : F '' (T k '' {p | p.2 ≠ 0}) = τ 0 '' {p | p.2 ≠ 0}) :
    TorusFilling (linkPiece T o) (linkPiece T' o') :=
  have hF : ∀ x : L.complement, F x ∈ L'.complement := fun x =>
    (himg.le ⟨x, x.2, rfl⟩).1
  have hsolid : ∀ p, solidMap τ 0 p ∈ L'.complement := fun p =>
    hτ ((range_solidMap τ 0).le ⟨p, rfl⟩)
  have hlf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      fun x : L.complement => (⟨F x, hF x⟩ : L'.complement) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (IsLocalDiffeomorphAt.comp (𝓡 3) M' (Manifold.isLocalDiffeomorph_subtype_val _ x)
        (hloc x x.2))
  have hls : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun p => (⟨solidMap τ 0 p, hsolid p⟩ : L'.complement) := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _) (isLocalDiffeomorph_solidMap τ 0 p)
  have hcore : ∀ x : L'.complement,
      (x : M') ∈ τ 0 '' {p | p.2 ≠ 0} ↔ (x : M') ∈ range (τ 0) ∧ (x : M') ∉ K.carrier := fun x => by
    constructor
    · rintro ⟨⟨t, w⟩, hw, hx⟩
      refine ⟨⟨_, hx⟩, fun hK => ?_⟩
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hK
      rw [← τ.core j s, ← hx] at hs
      exact hw (τ.injective hs).2.1.symm
    · rintro ⟨⟨⟨t, w⟩, hx⟩, hK⟩
      refine ⟨(t, w), fun hw => hK (mem_iUnion.2 ⟨0, t, ?_⟩), hx⟩
      rw [← hx, ← τ.core 0 t, show w = 0 from hw]
  have hrange : range (fun x : L.complement => (⟨F x, hF x⟩ : L'.complement)) =
      Subtype.val ⁻¹' K.carrierᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (himg.le ⟨y, y.2, rfl⟩).2
    · intro hx
      obtain ⟨y, hy, hyx⟩ := himg.ge ⟨x.2, hx⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have hpres : (o.restrictOpens L.complement).Preserves (o'.restrictOpens L'.complement)
      (fun x : L.complement => (⟨F x, hF x⟩ : L'.complement)) := fun x => by
    obtain ⟨A, hA, hAo⟩ := hor x x.2
    refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
    have h1 : mfderiv (𝓡 3) (𝓡 3) (F ∘ Subtype.val) x = mfderiv (𝓡 3) (𝓡 3) F (x : M) := by
      rw [mfderiv_comp x ((hloc x x.2).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
        Manifold.mfderiv_opens_subtype_val]
      rfl
    have h2 : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ fun y : L.complement =>
        (⟨F y, hF y⟩ : L'.complement)) x =
        mfderiv (𝓡 3) (𝓡 3) (fun y : L.complement => (⟨F y, hF y⟩ : L'.complement)) x := by
      rw [mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (hlf.mdifferentiable (by simp) x), Manifold.mfderiv_opens_subtype_val]
      rfl
    exact (DFunLike.congr_fun (h1.symm.trans h2) v :)
  have hunion : ∀ x : L'.complement,
      x ∈ range (fun x : L.complement => (⟨F x, hF x⟩ : L'.complement)) ∪
        range (fun p => (⟨solidMap τ 0 p, hsolid p⟩ : L'.complement)) := fun x => by
    by_cases hx : (x : M') ∈ K.carrier
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 hx
      refine Or.inr ⟨(Circle.exp s, 0), Subtype.ext ?_⟩
      show solidMap τ 0 _ = _
      rw [solidMap_exp, τ.core, ← Subsingleton.elim j 0, hs]
    · exact Or.inl (hrange.ge hx)
  have hinter : range (fun x : L.complement => (⟨F x, hF x⟩ : L'.complement)) ∩
      range (fun p => (⟨solidMap τ 0 p, hsolid p⟩ : L'.complement)) =
      (fun x : L.complement => (⟨F x, hF x⟩ : L'.complement)) '' range (punctEnd T k) := by
    ext x
    constructor
    · rintro ⟨hx, p, hp⟩
      rw [hrange] at hx
      obtain ⟨y, ⟨⟨t, w⟩, hw, hy⟩, hyx⟩ :=
        hslot.ge ((hcore x).2 ⟨(range_solidMap τ 0).le ⟨p, congrArg Subtype.val hp⟩, hx⟩)
      obtain ⟨q, -, hq⟩ : y ∈ punctMap T k '' {q | (fun _ : ℝ => True) q.2} := by
        rw [image_punctMap T k fun _ => True]
        exact ⟨(t, w), ⟨hw, trivial⟩, hy⟩
      refine ⟨_, mem_range_self q, Subtype.ext ?_⟩
      show F (punctMap T k q) = _
      rw [hq, hyx]
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      have h : F (punctMap T k q) ∈ τ 0 '' {p | p.2 ≠ 0} :=
        hslot.le ⟨_, ⟨_, smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero _), rfl⟩, rfl⟩
      obtain ⟨p, hp⟩ := (range_solidMap τ 0).ge (image_subset_range _ _ h)
      exact ⟨p, Subtype.ext hp⟩
  have himage : (fun p => (⟨solidMap τ 0 p, hsolid p⟩ : L'.complement)) '' {p | p.2 ≠ 0} =
      range (fun x : L.complement => (⟨F x, hF x⟩ : L'.complement)) ∩
        range (fun p => (⟨solidMap τ 0 p, hsolid p⟩ : L'.complement)) := by
    rw [hrange]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨((hcore _).1 ((image_solidMap_ne_zero τ 0).le ⟨p, hp, rfl⟩)).2, p, rfl⟩
    · rintro ⟨hx, p, rfl⟩
      obtain ⟨q, hq, hqp⟩ := (image_solidMap_ne_zero τ 0).ge
        ((hcore _).2 ⟨(range_solidMap τ 0).le ⟨p, rfl⟩, hx⟩)
      exact ⟨q, hq, Subtype.ext hqp⟩
  { incl := (⟨fun x => ⟨F x, hF x⟩, hlf.contMDiff.continuous⟩ : C(L.complement, L'.complement))
    isOpenEmbedding_incl := .of_continuous_injective_isOpenMap hlf.contMDiff.continuous
      (fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h))) hlf.isOpenMap
    isLocalDiffeomorph_incl := hlf
    preserves_incl := hpres
    slot := k
    endEquiv := e
    incl_torusEnd := fun i p =>
      Subtype.ext (hend i _ (smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero _)))
    solidTorus :=
      (⟨fun p => ⟨solidMap τ 0 p, hsolid p⟩, hls.contMDiff.continuous⟩ : C(_, L'.complement))
    isOpenEmbedding_solidTorus := .of_continuous_injective_isOpenMap hls.contMDiff.continuous
      (fun _ _ h => solidMap_injective τ 0 (congrArg Subtype.val h)) hls.isOpenMap
    isLocalDiffeomorph_solidTorus := hls
    range_union := eq_univ_of_forall hunion
    range_inter := hinter
    image_compl_core := himage }

variable {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {T' : Tube L'}
  {o' : Manifold.Orientation (𝓡 3) M'} {τ : Tube K} {F : M → M'} {k : Fin n}
  {e : {i // i ≠ k} ≃ Fin m}

theorem coe_linkFilling_incl {hinj hloc hor himg hτ hend hslot} (x : L.complement) :
    ((linkFilling T o T' o' τ F k e hinj hloc hor himg hτ hend hslot).incl x).1 = F x :=
  rfl

end SeibergWitten.TorsionSide

end
