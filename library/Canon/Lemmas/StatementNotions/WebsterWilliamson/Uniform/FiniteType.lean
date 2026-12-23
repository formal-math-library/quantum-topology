import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.ConstructibleStrata

/-!
# Locally constant sheaves of finite type

## Main result

* `WebsterWilliamson.Weil.isConstructibleAlongStrata_closureComplex`: the constant sheaves on the
  closures of the strata are constructible along the strata, if their values are finitely generated.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack LisseEtale

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  {K K' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p : LisseEtale S F}
  {Z : Set (PrimeSpectrum p.ring)}

theorem Weil.IsLocallyConstantOn.isLocallyConstantOfFiniteType (h : IsLocallyConstantOn K Z) :
    IsLocallyConstantOfFiniteType K Z := fun P hP ↦
  have ⟨q, f, hf, hP, V, _, h⟩ := h P hP
  ⟨q, f, hf, hP, V, Module.Finite.iff_fg.1 inferInstance, h⟩

theorem Weil.IsLocallyConstantOfFiniteType.isLocallyConstantOn
    (h : IsLocallyConstantOfFiniteType K Z) (hK : ∀ q : LisseEtale S F, Finite (K.obj.obj (op q))) :
    IsLocallyConstantOn K Z := fun P hP ↦
  have ⟨q, f, hf, hP, V, _, h⟩ := h P hP
  have := hK q
  ⟨q, f, hf, hP, V, inferInstance, h⟩

theorem Weil.IsLocallyConstantOfFiniteType.of_iso (e : K ≅ K')
    (h : IsLocallyConstantOfFiniteType K Z) : IsLocallyConstantOfFiniteType K' Z := fun P hP ↦ by
  obtain ⟨q, f, hf, hP, V, hV, h⟩ := h P hP
  refine ⟨q, f, hf, hP, V.map (e.hom.hom.app (op q)).hom, hV.map _, fun r g hg t T hT ↦ ?_⟩
  have key (v : K.obj.obj (op q)) : e.hom.hom.app _ (e.inv.hom.app _ t - K.obj.map g.op v) =
      t - K'.obj.map g.op (e.hom.hom.app _ v) := by
    rw [map_sub, inv_hom_app]
    exact congrArg (t - ·) congr($(e.hom.hom.naturality g.op) v)
  have key' (v : K.obj.obj (op q)) : e.inv.hom.app _ (t - K'.obj.map g.op (e.hom.hom.app _ v)) =
      e.inv.hom.app _ t - K.obj.map g.op v := by
    rw [← key, hom_inv_app]
  obtain ⟨v, hv, hv'⟩ := h r g hg (e.inv.hom.app _ t) T hT
  refine ⟨⟨_, v, v.2, rfl⟩, (congrArg (VanishesAt K' · T) (key v)).mp (hv.app e.hom), ?_⟩
  rintro ⟨_, u, hu, rfl⟩ hu'
  exact Subtype.ext (congrArg (e.hom.hom.app _) congr(($(hv' ⟨u, hu⟩
    ((congrArg (VanishesAt K · T) (key' u)).mp (hu'.app e.inv)))).1))

end

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]

/-- A constant sheaf on a closed substack, with finitely generated values, is locally constant of
finite type on the subsets that lie in the closed substack or do not meet it. -/
theorem isLocallyConstantOfFiniteType_constant [Algebra.IsAlgebraic k F] {S : QuotientStack k}
    {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) {Z : Set (SemiInvariant S)}
    {m : ℕᵒᵖ} [Module.Finite R (M.obj m)] {p : LisseEtale S F} {D : Set (PrimeSpectrum p.ring)}
    (hD : D ⊆ (p.toChart m.unop).locus Z ∨ Disjoint D ((p.toChart m.unop).locus Z)) :
    Weil.IsLocallyConstantOfFiniteType
      (((toSystem S F R).obj (locallyConstantSheaf F M θ Z)).obj.a.obj m) D := fun P hP ↦ by
  let K := ((toSystem S F R).obj (locallyConstantSheaf F M θ Z)).obj.a.obj m
  let c : M.obj m →ₗ[R] LocallyConstant ((p.toChart m.unop).locus Z) (M.obj m) :=
    LocallyConstant.constₗ _
  have key {r : LisseEtale S F} (g : r ⟶ p) (t : K.obj.obj (op r)) (T : PrimeSpectrum r.ring)
      (x : M.obj m) : Weil.VanishesAt K (t - K.obj.map g.op (c x)) T ↔
        ∀ h : T ∈ (r.toChart m.unop).locus Z, DFunLike.coe
          (F := LocallyConstant ((r.toChart m.unop).locus Z) (M.obj m)) t ⟨T, h⟩ = x := by
    refine (vanishesAt_levelSheaf_iff _ _).trans ((exists_map_eq_zero_iff M θ Z
      (p := r.toChart m.unop) _ T).trans (forall_congr' fun h ↦ sub_eq_zero.trans ?_))
    have h₁ := (ConcreteCategory.congr_hom (valueMap_chartMap θ g (le_refl m.unop)) x).trans
      (ConcreteCategory.congr_hom (M.map_id _) x)
    exact ⟨fun h ↦ h.trans h₁, fun h ↦ h.trans h₁.symm⟩
  have hg {r : LisseEtale S F} (g : r ⟶ p) (T : PrimeSpectrum r.ring) :
      T ∈ (r.toChart m.unop).locus Z ↔
        T.comap g.algHom.toRingHom ∈ (p.toChart m.unop).locus Z :=
    (Chart.comap_mem_locus Z (f := LisseEtale.chartMap g (le_refl m.unop))).symm
  obtain hD | hD := hD
  · refine ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, LinearMap.range c,
      Module.Finite.iff_fg.1 (Module.Finite.range c), fun r g _ t T hT ↦ ?_⟩
    rw [Category.comp_id] at hT
    have hT' := (hg g T).2 (hD hT)
    refine ⟨⟨c (DFunLike.coe (F := LocallyConstant ((r.toChart m.unop).locus Z) (M.obj m)) t
      ⟨T, hT'⟩), _, rfl⟩, (key g t T _).2 fun _ ↦ rfl, ?_⟩
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (congrArg c ((key g t T x).1 hx hT').symm)
  · refine ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, ⊥, Submodule.fg_bot, fun r g _ t T hT ↦
      ⟨0, ?_, fun v _ ↦ Subsingleton.elim v 0⟩⟩
    rw [Category.comp_id] at hT
    have := (key g t T 0).2 fun h ↦ (hD.notMem_of_mem_left hT ((hg g T).1 h)).elim
    rwa [map_zero] at this

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

namespace Weil

theorem isConstructibleAlongStrata_of_strataSystem [IsAlgClosure k F] {R : Type} [CommRing R]
    {K : Plus (WeilSystem (braidStack w k) F R)}
    (hK : cohomologyProperty (strataSystem w k F R) K) : IsConstructibleAlongStrata K :=
  fun j m p J ↦ (isLocallyConstantOn_of_strataSystem hK j m p J).isLocallyConstantOfFiniteType

/-- The constant sheaf on the closure of a stratum is constructible along the strata, up to a shift,
if its values are finitely generated. -/
theorem isConstructibleAlongStrata_closureComplex [IsAlgClosure k F] {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} [∀ m, Module.Finite R (M.obj m)] (θ : Aut M)
    (S : Finset (Fin w.length)) (a : ℤ) :
    IsConstructibleAlongStrata ((closureComplex (k := k) F θ S)⟦a⟧) := fun j m p J ↦ by
  obtain ⟨e⟩ := nonempty_foldr_closedPart_constant_iso (k := k) (F := F) θ S
  have i := (shiftFunctor _ a).mapIso (e.symm ≪≫ (singlePlusIso (toSystem _ F R)).app _)
  by_cases hj : j = -a
  · obtain ⟨i'⟩ := nonempty_homology_iso ⟨i⟩ hj
    refine (isLocallyConstantOfFiniteType_constant θ ?_).of_iso ((member m).mapIso i'.symm)
    by_cases hS : S ⊆ J
    · refine .inl fun P hP c ⟨b, hb, hc⟩ ↦ ?_
      subst hc
      exact (hP b).2 (hS hb)
    · obtain ⟨b, hb, hb'⟩ := Finset.not_subset.1 hS
      refine .inr (Set.disjoint_left.2 fun P hP h ↦ hb' ((hP b).1 (h _ ⟨b, hb, rfl⟩)))
  · have h := (IsZero.iff_id_eq_zero _).1 (isZero_homology ⟨i⟩ hj)
    exact fun P _ ↦ ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, ⊥, Submodule.fg_bot, fun r g _ t T _ ↦
      ⟨0, ⟨r, 𝟙 r, .id, ⟨T, rfl⟩, congr(($h).hom.f.app m |>.hom.app (op r) _)⟩,
        fun v _ ↦ Subsingleton.elim v 0⟩⟩

end Weil

end WebsterWilliamson
