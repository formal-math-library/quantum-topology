import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Canon.NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.Discriminant

universe w w' v u

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace CategoryTheory.Sheaf

section Hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Hom into a zero sheaf is zero: `Hom(F, 0) = 0`. -/
theorem homAb_isZero_of_isZero_right (F : Sheaf J AddCommGrpCat.{max u v})
    {G : Sheaf J AddCommGrpCat.{max u v}} (hG : IsZero G) : IsZero (F.homAb G) :=
  (Sheaf.homAbFunctor F).map_isZero hG

/-- Hom out of a zero sheaf has trivial sections: `Hom(0, G)(X) = 0`. -/
theorem homAb_subsingleton_of_isZero {F : Sheaf J AddCommGrpCat.{max u v}}
    (G : Sheaf J AddCommGrpCat.{max u v}) (hF : IsZero F) (X : Cᵒᵖ) :
    Subsingleton ((F.homAb G).1.obj X) :=
  ⟨fun _ _ => NatTrans.ext (funext fun Z =>
    (((evaluation _ _).obj (op Z.unop.left)).map_isZero
      ((sheafToPresheaf J _).map_isZero hF)).eq_of_src _ _)⟩

/-- Hom out of a zero sheaf is the zero sheaf. -/
theorem homAb_isZero_of_isZero_left {F : Sheaf J AddCommGrpCat.{max u v}}
    (G : Sheaf J AddCommGrpCat.{max u v}) (hF : IsZero F) : IsZero (F.homAb G) :=
  (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    AddCommGrpCat.ext fun _ => (homAb_subsingleton_of_isZero G hF X).elim _ _)))

/-- The identity of `F` is a nonzero section of `Hom(F, F)` over `X` when `F(X) ≠ 0`. -/
theorem homAb_id_ne_zero (F : Sheaf J AddCommGrpCat.{max u v}) (X : Cᵒᵖ)
    [Nontrivial (F.1.obj X)] :
    (show (F.homAb F).1.obj X from 𝟙 ((Over.forget X.unop).op ⋙ F.1)) ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : F.1.obj X)
  exact hx (congrArg (fun a : (Over.forget X.unop).op ⋙ F.1 ⟶ (Over.forget X.unop).op ⋙ F.1 =>
    a.app (op (Over.mk (𝟙 X.unop))) x) h)

variable [HasSheafify J AddCommGrpCat.{max u v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{max u v})]

/-- The dual complex `RHom(F, G_m)` has no cohomology in negative degrees. -/
theorem dualComplex_isGE_zero (F : Sheaf J AddCommGrpCat.{max u v})
    {Gm : Sheaf J AddCommGrpCat.{max u v}} (R : InjectiveResolution Gm) :
    (F.dualComplex R).IsGE 0 := by
  show (DerivedCategory.Q.obj (((Sheaf.homAbFunctor F).mapHomologicalComplex _).obj
    R.cochainComplex)).IsGE 0
  have : CochainComplex.IsStrictlyGE
      (((Sheaf.homAbFunctor F).mapHomologicalComplex _).obj R.cochainComplex) 0 :=
    ⟨fun i hi => (Sheaf.homAbFunctor F).map_isZero
      (R.cochainComplex.isZero_X_of_isStrictlySupported _ i hi)⟩
  exact (DerivedCategory.isGE_Q_obj_iff _ 0).2 inferInstance

/-- The dual complex of the zero sheaf is zero. -/
theorem dualComplex_isZero_of_isZero {F : Sheaf J AddCommGrpCat.{max u v}}
    {Gm : Sheaf J AddCommGrpCat.{max u v}} (hF : IsZero F) (R : InjectiveResolution Gm) :
    IsZero (F.dualComplex R) :=
  DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun _ => (homAb_isZero_of_isZero_left _ hF).eq_of_src _ _))

end Hom

section Pairings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- Pairing with the identity class `1 ∈ Ext^0(F, F)` is the identity of `H^s_x(X, F)`. -/
theorem extSupportPairing_mk₀_id {U T : C} (j : U ⟶ T) (F : Sheaf J AddCommGrpCat.{v}) (s : ℕ)
    (y : cohomologyWithSupports j F s) :
    extSupportPairing j F F 0 s s (add_zero s) (Ext.mk₀ (𝟙 F)) y = y :=
  Ext.comp_mk₀_id y

/-- In degrees `0`, the pairing of `f : F ⟶ G` with `g : i_*ℤ ⟶ F` is `g ≫ f`. -/
theorem extSupportPairing_mk₀_mk₀ {U T : C} (j : U ⟶ T) {F G : Sheaf J AddCommGrpCat.{v}}
    (f : F ⟶ G) (g : supportSheaf j ⟶ F) :
    extSupportPairing j F G 0 0 0 rfl (Ext.mk₀ f) (Ext.mk₀ g) = Ext.mk₀ (g ≫ f) :=
  Ext.mk₀_comp_mk₀ g f

/-- If the edge map sends `a` to `1 ∈ Ext^0(G_m, G_m)`, then `⟨a, y⟩ = tr(y)`. -/
theorem localDualityPairing_of_edge_eq_id {U T : C} (j : U ⟶ T)
    {ND Gm : Sheaf J AddCommGrpCat.{v}}
    (edge : ND.H 0 →+ Ext Gm Gm 0)
    (tr : cohomologyWithSupports j Gm 3 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) (a : ND.H 0)
    (ha : edge a = Ext.mk₀ (𝟙 Gm)) (y : cohomologyWithSupports j Gm 3) :
    localDualityPairing j 0 3 rfl edge tr a y = tr y :=
  (congrArg (fun e => tr (y.comp e (show 3 + 0 = 3 from rfl))) ha).trans
    (congrArg tr (Ext.comp_mk₀_id y))

/-- The zero edge map gives the zero pairing. -/
theorem localDualityPairing_zero_edge {U T : C} (j : U ⟶ T)
    {N ND Gm : Sheaf J AddCommGrpCat.{v}} (r s : ℕ) (h : s + r = 3)
    (tr : cohomologyWithSupports j Gm 3 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    localDualityPairing (N := N) (ND := ND) j r s h 0 tr = 0 := by
  ext a y
  simp [localDualityPairing]

end Pairings

section Degenerate

/-- The sheaf on the point (trivial topology) with sections `ℚ/ℤ`. -/
abbrev pointQZSheaf : Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) AddCommGrpCat.{0} :=
  ⟨(Functor.const _).obj (AddCommGrpCat.of (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))),
    Presheaf.isSheaf_bot _⟩

/-- Global sections `F ↦ F(pt)` of an abelian sheaf on the point. -/
abbrev pointSections : Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
    AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⟨⟨⟩⟩)

end Degenerate

section Trace

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- The flat trace agrees with the étale trace through the comparison isomorphism. -/
theorem flatSupportTrace_apply_comparison {Jfl : GrothendieckTopology C}
    [HasSheafify Jfl AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf Jfl AddCommGrpCat.{v})]
    {U T : C} (j : U ⟶ T) {Get : Sheaf J AddCommGrpCat.{v}} {Gfl : Sheaf Jfl AddCommGrpCat.{v}}
    (c : cohomologyWithSupports j Get 3 ≃+ cohomologyWithSupports j Gfl 3)
    (t : cohomologyWithSupports j Get 3 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
    (x : cohomologyWithSupports j Get 3) : flatSupportTrace j c t (c x) = t x :=
  congrArg t (c.symm_apply_apply x)

/-- When the comparison is the identity (one site), the flat trace is the given trace. -/
theorem flatSupportTrace_refl {U T : C} (j : U ⟶ T) (G : Sheaf J AddCommGrpCat.{v})
    (t : cohomologyWithSupports j G 3 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    flatSupportTrace j (AddEquiv.refl _) t = t :=
  AddMonoidHom.ext fun _ => rfl

end Trace

section PointHom

/-- The sheaf on the point (trivial topology) with sections `A`. -/
abbrev pointSheaf (A : AddCommGrpCat.{0}) :
    Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) AddCommGrpCat.{0} :=
  ⟨(Functor.const _).obj A, Presheaf.isSheaf_bot _⟩

/-- `Hom(F, G)` is not symmetric in `F` and `G`: on the point, `Hom(ℤ, ℤ/2)` has a nonzero
section (reduction mod `2`), while `Hom(ℤ/2, ℤ)` is the zero sheaf. -/
theorem homAb_int_zmodTwo_asymm :
    Nontrivial (((pointSheaf (.of ℤ)).homAb (pointSheaf (.of (ZMod 2)))).1.obj
        (op ⟨⟨⟩⟩)) ∧
      IsZero ((pointSheaf (.of (ZMod 2))).homAb (pointSheaf (.of ℤ))) := by
  refine ⟨⟨show (Over.forget _).op ⋙ _ ⟶ (Over.forget _).op ⋙ _ from
    { app _ := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)) }, 0, fun h => ?_⟩, ?_⟩
  · have := congrArg (fun a : (Over.forget (⟨⟨⟩⟩ : Discrete PUnit.{1})).op ⋙
        (pointSheaf (.of ℤ)).1 ⟶ (Over.forget _).op ⋙ (pointSheaf (.of (ZMod 2))).1 =>
      (a.app (op (Over.mk (𝟙 _)))).hom (1 : ℤ)) h
    exact absurd this (by simp; decide)
  · have key (X : (Discrete PUnit.{1})ᵒᵖ) :
        Subsingleton (((pointSheaf (.of (ZMod 2))).homAb (pointSheaf (.of ℤ))).1.obj X) :=
      ⟨fun φ ψ => NatTrans.ext (funext fun Z => AddCommGrpCat.ext fun x => by
        have h0 (f : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ) (x : ZMod 2) :
            f.hom x = 0 := by
          have h2 : (2 : ℤ) • f.hom x = 0 := by
            rw [← map_zsmul, show (2 : ℤ) • x = 0 by fin_cases x <;> decide, map_zero]
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        exact (h0 (φ.app Z) x).trans (h0 (ψ.app Z) x).symm)⟩
    exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
      AddCommGrpCat.ext fun _ => (key X).elim _ _)))

end PointHom

end CategoryTheory.Sheaf

/-- `M^D` is Mathlib's internal Hom representation `Hom(M, K_s^×)`, `(gf)(m) = g f(g⁻¹m)`, into
the units with their Galois action (not with the trivial action). -/
theorem Rep.unitsDual_eq_ihom (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks]
    (M : Rep.{u} ℤ (Ks ≃ₐ[K] Ks)) :
    Rep.unitsDual K Ks M = (Rep.ihom M).obj (Rep.ofMulDistribMulAction (Ks ≃ₐ[K] Ks) Ksˣ) :=
  rfl

/-- `ℤ^D ≅ K_s^×`: evaluation at `1` is a bijection `Hom(ℤ, K_s^×) → K_s^×`. -/
theorem Rep.unitsDual_trivial_int_bijective (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] :
    Function.Bijective (fun f : (Rep.unitsDual K Ks (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)).V =>
      (show ℤ →ₗ[ℤ] Additive Ksˣ from f) 1) :=
  (LinearMap.ringLmapEquivSelf ℤ ℤ (Additive Ksˣ)).bijective

/-- `0^D = 0`: the dual of the zero representation is zero. -/
theorem Rep.unitsDual_zero_subsingleton (K Ks : Type u) [Field K] [Field Ks] [Algebra K Ks] :
    Subsingleton (Rep.unitsDual K Ks (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) PUnit.{u + 1})).V :=
  ⟨fun f g => LinearMap.ext (M := PUnit.{u + 1}) fun _ =>
    (LinearMap.map_zero f).trans (LinearMap.map_zero g).symm⟩

namespace NumberField

open IsDedekindDomain WithZero

/-- The local invariants on `H = ℚ/ℤ`, identity restrictions and identity traces form a trace
system: the compatibilities are consistent. -/
theorem compactSupportTraceSystem_nonempty (K : Type) [Field K] [NumberField K] :
    Nonempty (CompactSupportTraceSystem K (fun _ => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
      (fun _ => AddMonoidHom.id _)
      (fun _ v _ β =>
        BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) β)
      (fun _ _ β => β.archimedeanInvariant)) :=
  ⟨⟨fun _ => AddEquiv.refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-- With zero restrictions there is no trace system: `trace_res` at `S ⊆ S` would force
`trace S = 0`, which is no isomorphism onto `ℚ/ℤ`. The law excludes this family. -/
theorem isEmpty_compactSupportTraceSystem_res_zero (K : Type) [Field K] [NumberField K] :
    IsEmpty (CompactSupportTraceSystem K (fun _ => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
      (fun _ => 0)
      (fun _ v _ β =>
        BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) β)
      (fun _ _ β => β.archimedeanInvariant)) := by
  refine ⟨fun t => ?_⟩
  have h1 := t.trace_res (subset_refl (∅ : Finset _)) (QuotientAddGroup.mk (1 / 2 : ℚ))
  simp only [AddMonoidHom.zero_apply, map_zero] at h1
  have := (t.trace ∅).injective (h1.symm.trans (by rw [map_zero]))
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at this
  obtain ⟨k, hk⟩ := this
  have : ((2 * k : ℤ) : ℚ) = 1 := by
    rw [zsmul_eq_mul, mul_one] at hk
    field_simp at hk
    push_cast
    linarith
  have : (2 * k : ℤ) = 1 := by exact_mod_cast this
  omega

/-- In a trace system the maps `H^3_c(V, G_m) → H^3_c(U, G_m)` are injective. -/
theorem CompactSupportTraceSystem.res_injective {K : Type} [Field K] [NumberField K]
    {H : Finset (HeightOneSpectrum (𝓞 K)) → Type*} [∀ S, AddCommGroup (H S)]
    {res : ∀ {S T : Finset (HeightOneSpectrum (𝓞 K))}, S ⊆ T → H T →+ H S}
    {locFin : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)),
      v ∈ S → BrauerGroup.{0, 0} (v.adicCompletion K) → H S}
    {locInf : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (w : InfinitePlace K),
      BrauerGroup.{0, 0} w.Completion → H S}
    (t : CompactSupportTraceSystem K H res locFin locInf)
    {S T : Finset (HeightOneSpectrum (𝓞 K))}
    (h : S ⊆ T) : Function.Injective (res h) := fun x y hxy =>
  (t.trace T).injective (by rw [← t.trace_res h x, ← t.trace_res h y, hxy])

/-- Degenerate witness over `K = ℚ`: every `H S` is `ℚ/ℤ` itself, the restrictions and traces
are identities and the maps `Br(K_v) → H S` are the local invariants, so the laws hold by
definition. Not the trace on the true groups `H^3_c(U_S, G_m)`. -/
def compactSupportTraceSystemRat :
    CompactSupportTraceSystem ℚ (fun _ => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
      (fun _ => AddMonoidHom.id _)
      (fun _ v _ β =>
        BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) β)
      (fun _ _ β => β.archimedeanInvariant) :=
  ⟨fun _ => AddEquiv.refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end NumberField

namespace AlgebraicGeometry.GroupScheme

/-- The split torus `G_m^n = Spec O_Y[ℤ^n]` over `Y`. -/
abbrev splitTorus (Y : Scheme.{u}) (n : ℕ) : CommGrp (Over Y) :=
  (Over.pullback Y.toSpecΓ).mapCommGrp.obj
    ⟨(Spec (.of (MonoidAlgebra Γ(Y, ⊤) (Multiplicative (Fin n → ℤ))))).asOver
      (Spec Γ(Y, ⊤))⟩

/-- Every split torus `G_m^n`, including the trivial one `n = 0`, is a torus. -/
theorem isTorus_splitTorus (Y : Scheme.{u}) (n : ℕ) : IsTorus (splitTorus Y n) :=
  ⟨Y, 𝟙 Y, inferInstance, inferInstance, inferInstance, n,
    ⟨(Functor.mapCommGrpNatIso Over.pullbackId).app _ ≪≫ Functor.mapCommGrpIdIso.app _⟩⟩

/-- The trivial group scheme has no nonzero characters: `X^*(1)(V) = 0`. -/
theorem characterPresheaf_trivial_subsingleton {U : Scheme.{u}} (V : (Over U)ᵒᵖ) :
    Subsingleton ((characterPresheaf (CommGrp.trivial (Over U))).obj V) :=
  ⟨fun φ ψ => NatTrans.ext (funext fun Z => AddCommGrpCat.ext fun x => by
    have hx : x = 0 := CartesianMonoidalCategory.toUnit_unique (C := Over U) _ _
    rw [hx, map_zero, map_zero])⟩

/-- The sheaf of characters depends on `T`: the trivial group scheme has no nonzero characters,
`X^*(1)(V) = 0`, on `characterSheaf` (the sheaf, not only the presheaf). -/
theorem characterSheaf_trivial_subsingleton {U : Scheme.{u}} (V : (Over U)ᵒᵖ) :
    Subsingleton ((characterSheaf (CommGrp.trivial (Over U))).1.obj V) :=
  ⟨fun φ ψ => NatTrans.ext (funext fun Z => AddCommGrpCat.ext fun x => by
    have hx : x = 0 :=
      ULift.ext _ _ (CartesianMonoidalCategory.toUnit_unique (C := Over U) _ _)
    rw [hx, map_zero, map_zero])⟩

/-- `ℤ ≅ ℤ^1` multiplicatively (`ZMod 0 = ℤ`). -/
abbrev zmodZeroEquivFinOne : Multiplicative (ZMod 0) ≃* Multiplicative (Fin 1 → ℤ) :=
  AddEquiv.toMultiplicative (AddEquiv.funUnique (Fin 1) ℤ).symm

/-- `Spec R[ℤ] ≅ Spec R[ℤ^1]` as commutative group schemes over `Spec R`. -/
def muZeroIsoAffine (R : CommRingCat.{u}) :
    (⟨(Spec (.of (MonoidAlgebra R (Multiplicative (ZMod 0))))).asOver (Spec R)⟩ :
      CommGrp (Over (Spec R))) ≅
      ⟨(Spec (.of (MonoidAlgebra R (Multiplicative (Fin 1 → ℤ))))).asOver (Spec R)⟩ :=
  let φ := ((bialgSpec R).map (CommBialgCat.isoMk
    (MonoidAlgebra.domCongrBialgEquiv R R zmodZeroEquivFinOne.symm)).hom.op)
  let e : (Spec (.of (MonoidAlgebra R (Multiplicative (ZMod 0))))).asOver (Spec R) ≅
      (Spec (.of (MonoidAlgebra R (Multiplicative (Fin 1 → ℤ))))).asOver (Spec R) :=
    (Mon.forget _).mapIso ((bialgSpec R).mapIso (CommBialgCat.isoMk
      (MonoidAlgebra.domCongrBialgEquiv R R zmodZeroEquivFinOne.symm)).op)
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom φ.hom)
  CommGrp.mkIso' e

/-- `G_m = mu Y 0` is a torus (rank `1`, trivial covering). -/
theorem isTorus_mu_zero (Y : Scheme.{u}) : IsTorus (mu Y 0) :=
  ⟨Y, 𝟙 Y, inferInstance, inferInstance, inferInstance, 1,
    ⟨(Functor.mapCommGrpNatIso Over.pullbackId).app _ ≪≫ Functor.mapCommGrpIdIso.app _ ≪≫
      (Over.pullback Y.toSpecΓ).mapCommGrp.mapIso (muZeroIsoAffine Γ(Y, ⊤))⟩⟩

/-- The ring map `Γ(U)[ℤ] → Γ(U)`, `t ↦ c`, of a unit `c ∈ Γ(U, O_U)^×`. -/
abbrev unitEval {U : Scheme.{u}} (c : Γ(U, ⊤)ˣ) :
    MonoidAlgebra Γ(U, ⊤) (Multiplicative (ZMod 0)) →ₐ[Γ(U, ⊤)] Γ(U, ⊤) :=
  MonoidAlgebra.lift Γ(U, ⊤) Γ(U, ⊤) (Multiplicative (ZMod 0))
    ((Units.coeHom _).comp (zpowersHom _ c))

/-- The `U`-point of `G_m = mu U 0` given by a unit `c ∈ Γ(U, O_U)^×`. -/
def muZeroPoint {U : Scheme.{u}} (c : Γ(U, ⊤)ˣ) : Over.mk (𝟙 U) ⟶ (mu U 0).X :=
  Over.homMk (pullback.lift (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (unitEval c).toRingHom))
    (𝟙 U) (by
      show (U.toSpecΓ ≫ Spec.map _) ≫ Spec.map (CommRingCat.ofHom
        (algebraMap Γ(U, ⊤) (MonoidAlgebra Γ(U, ⊤) (Multiplicative (ZMod 0))))) = 𝟙 U ≫ _
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Category.id_comp]
      conv_rhs => rw [← Category.comp_id U.toSpecΓ]
      congr 1
      rw [← Spec.map_id]
      congr 1
      ext x
      exact (unitEval c).commutes x))
    (pullback.lift_snd _ _ _)

theorem muZeroPoint_injective {U : Scheme.{u}} {c d : Γ(U, ⊤)ˣ}
    (h : muZeroPoint c = muZeroPoint d) : c = d := by
  have h1 := congrArg CommaMorphism.left h =≫ pullback.fst _ _
  dsimp only [muZeroPoint] at h1
  erw [pullback.lift_fst, pullback.lift_fst] at h1
  have e : U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (unitEval c).toRingHom) =
      U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (unitEval d).toRingHom) := h1
  have e2 := congrArg (fun g : U ⟶ _ => g.appTop) e
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
    cancel_epi] at e2
  have e3 := congrArg
    (fun g => g.hom (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1)) e2
  change (unitEval c) (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1) =
    (unitEval d) (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1) at e3
  rw [unitEval, unitEval, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single] at e3
  change (1 : Γ(U, ⊤)) • ((c ^ (1 : ℤ) : Γ(U, ⊤)ˣ) : Γ(U, ⊤)) =
    (1 : Γ(U, ⊤)) • ((d ^ (1 : ℤ) : Γ(U, ⊤)ˣ) : Γ(U, ⊤)) at e3
  exact Units.ext (by simpa using e3)

/-- `X^*(G_m)` is not the zero sheaf: when `Γ(U, O_U)` has a unit `c ≠ 1`, the identity character
of `G_m` is a nonzero global section of `X^*(G_m)`. -/
theorem characterSheaf_mu_zero_id_ne_zero {U : Scheme.{u}} (c : Γ(U, ⊤)ˣ) (hc : c ≠ 1) :
    (show (characterSheaf (mu U 0)).1.obj (op (Over.mk (𝟙 U))) from
      𝟙 ((Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1)) ≠ 0 := by
  intro h
  have key : ∀ d : Γ(U, ⊤)ˣ, (ULift.up.{u + 1} (Additive.ofMul (muZeroPoint d)) :
      (pointsSheaf (mu U 0)).1.obj (op (Over.mk (𝟙 U)))) = 0 := fun d => by
    have := congrArg (fun a : (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 ⟶
      (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 =>
        a.app (op (Over.mk (𝟙 (Over.mk (𝟙 U)))))
          (ULift.up (Additive.ofMul (muZeroPoint d)))) h
    simp only at this
    exact this
  exact hc (muZeroPoint_injective (congrArg (fun x => Additive.toMul (ULift.down x))
    ((key c).trans (key 1).symm)))

section Oracles

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.Discriminant

/-- The coordinate of the `U`-point `muZeroPoint c` of `G_m` is `c`. -/
theorem muCoordinate_muZeroPoint {U : Scheme.{u}} (c : Γ(U, ⊤)ˣ) :
    muCoordinate (muZeroPoint c) = (c : Γ(U, ⊤)) := by
  change ((Scheme.ΓSpecIso _).inv ≫ ((muZeroPoint c).left ≫ pullback.fst _ _).appTop).hom _ = _
  have e : (muZeroPoint c).left ≫ pullback.fst _ _ =
      U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (unitEval c).toRingHom) := pullback.lift_fst _ _ _
  refine (congrArg (fun g : U ⟶ Spec (.of (MonoidAlgebra Γ(U, ⊤) (Multiplicative (ZMod 0)))) =>
    ((Scheme.ΓSpecIso _).inv ≫ g.appTop).hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1)) e).trans ?_
  dsimp only
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  change unitEval c (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1) = _
  rw [unitEval, MonoidAlgebra.lift_single, one_smul]
  exact congrArg Units.val (zpow_one c)

/-- Weak form of `X^*(G_m) = ℤ`: when `Γ(U, O_U)` has a unit of infinite order,
`k ↦ (t ↦ t^k)` is an injective map from `ℤ` to the global characters of `G_m`. -/
theorem characterSheaf_mu_zero_zsmul_injective {U : Scheme.{u}} (c : Γ(U, ⊤)ˣ)
    (hc : ¬ IsOfFinOrder c) :
    Function.Injective (fun k : ℤ => k • (show (characterSheaf (mu U 0)).1.obj
      (op (Over.mk (𝟙 U))) from 𝟙 ((Over.forget (Over.mk (𝟙 U))).op ⋙
        (pointsSheaf (mu U 0)).1))) := by
  set s : (characterSheaf (mu U 0)).1.obj (op (Over.mk (𝟙 U))) :=
    𝟙 ((Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1)
  suffices h0 : ∀ k : ℤ, k • s = 0 → k = 0 by
    intro a b h
    exact sub_eq_zero.mp (h0 _ (by simp only at h; simp [sub_zsmul, h]))
  intro k hk
  by_contra hk0
  set y := muZeroPoint c
  have hy : y ^ k = 1 := by
    have hk' : (k • 𝟙 ((Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1) :
        (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 ⟶ _) = 0 := hk
    have := congrArg (fun a : (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 ⟶
      (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 =>
        (a.app (op (Over.mk (𝟙 (Over.mk (𝟙 U)))))).hom (ULift.up (Additive.ofMul y))) hk'
    simp only [NatTrans.app_zsmul, NatTrans.app_zero, NatTrans.id_app, AddCommGrpCat.hom_zsmul,
      AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero] at this
    have h3 : k • (ULift.up (Additive.ofMul y) :
        ULift (Additive (Over.mk (𝟙 U) ⟶ (mu U 0).X))) = 0 := this
    have h4 : k • Additive.ofMul y = 0 := congrArg ULift.down h3
    rw [← ofMul_zpow] at h4
    exact Additive.ofMul.injective h4
  obtain ⟨m, hm, hym⟩ := (isOfFinOrder_iff_pow_eq_one).1
    ((isOfFinOrder_iff_zpow_eq_one).2 ⟨k, hk0, hy⟩)
  have hpow : ∀ j : ℕ, muCoordinate (y ^ (j + 1)) = (c : Γ(U, ⊤)) ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp [muCoordinate_muZeroPoint, y]
    | succ j ih => rw [pow_succ, muCoordinate_mul, ih, muCoordinate_muZeroPoint]; ring
  have e := hpow m
  rw [pow_succ, hym, one_mul, muCoordinate_muZeroPoint, pow_succ] at e
  have e' : (c ^ m * c : Γ(U, ⊤)ˣ) = 1 * c :=
    Units.ext (by push_cast; rw [one_mul]; exact e.symm)
  exact hc ((isOfFinOrder_iff_pow_eq_one).2 ⟨m, hm, mul_right_cancel e'⟩)

/-- Every point of `μ_2` squares to `1`. -/
theorem mu_two_mul_self {S : Scheme.{u}} {T : Over S} (x : T ⟶ (mu S 2).X) : x * x = 1 := by
  have h1 : muCoordinate (1 : T ⟶ (mu S 2).X) = 1 := by
    have e1 := muCoordinate_mul (1 : T ⟶ (mu S 2).X) 1
    have e2 := muCoordinate_pow (1 : T ⟶ (mu S 2).X)
    rw [mul_one] at e1
    rw [sq, ← e1] at e2
    exact e2
  apply muCoordinate_injective
  rw [muCoordinate_mul, h1, ← sq, muCoordinate_pow]

/-- The bialgebra map `R[ℤ] → R[ℤ/2]`, `t ↦ t`. -/
abbrev muTwoGmBialgHom (R : CommRingCat.{u}) :
    MonoidAlgebra R (Multiplicative (ZMod 0)) →ₐc[R]
      MonoidAlgebra R (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.mapDomainBialgHom R
    (AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_zero 2) (ZMod 2)).toAddMonoidHom)

/-- `μ_2 ⊆ G_m` over `Spec R`, as commutative group schemes. -/
def muTwoGmAffine (R : CommRingCat.{u}) :
    (⟨(Spec (.of (MonoidAlgebra R (Multiplicative (ZMod 2))))).asOver (Spec R)⟩ :
      CommGrp (Over (Spec R))) ⟶
      ⟨(Spec (.of (MonoidAlgebra R (Multiplicative (ZMod 0))))).asOver (Spec R)⟩ :=
  InducedCategory.homMk (Grp.homMk'
    ((bialgSpec R).map (CommBialgCat.ofHom (muTwoGmBialgHom R)).op))

/-- The inclusion `μ_2 ⊆ G_m` over `U`. -/
def muTwoToGm (U : Scheme.{u}) : (mu U 2).X ⟶ (mu U 0).X :=
  ((Over.pullback U.toSpecΓ).mapCommGrp.map (muTwoGmAffine Γ(U, ⊤))).hom.hom.hom

/-- The inclusion `μ_2 ⊆ G_m` is a homomorphism. -/
instance (U : Scheme.{u}) : IsMonHom (muTwoToGm U) :=
  inferInstanceAs (IsMonHom
    ((Over.pullback U.toSpecΓ).mapCommGrp.map (muTwoGmAffine Γ(U, ⊤))).hom.hom.hom)

/-- The inclusion `μ_2 ⊆ G_m` keeps the coordinate of a point. -/
theorem muCoordinate_muTwoToGm {U : Scheme.{u}} {T : Over U} (z : T ⟶ (mu U 2).X) :
    muCoordinate (z ≫ muTwoToGm U) = muCoordinate z := by
  have e : (z ≫ muTwoToGm U).left ≫ pullback.fst _ _ = (z.left ≫ pullback.fst _ _) ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (muTwoGmBialgHom Γ(U, ⊤)))) :=
    (Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  change ((Scheme.ΓSpecIso _).inv ≫
    ((z ≫ muTwoToGm U).left ≫ pullback.fst _ _).appTop).hom _ = _
  refine (congrArg
    (fun g : T.left ⟶ Spec (.of (MonoidAlgebra Γ(U, ⊤) (Multiplicative (ZMod 0)))) =>
      ((Scheme.ΓSpecIso _).inv ≫ g.appTop).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1)) e).trans ?_
  have key {W : Scheme.{u}} {A B : CommRingCat.{u}} (φ : A ⟶ B) (w : W ⟶ Spec B) (x : A) :
      ((Scheme.ΓSpecIso A).inv ≫ (w ≫ Spec.map φ).appTop).hom x =
        ((Scheme.ΓSpecIso B).inv ≫ w.appTop).hom (φ.hom x) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
    rfl
  refine (key _ (z.left ≫ pullback.fst _ _) _).trans (congrArg
    ((Scheme.ΓSpecIso _).inv ≫ (z.left ≫ pullback.fst _ _).appTop).hom ?_)
  exact (MonoidAlgebra.mapDomainBialgHom_single _ _ _).trans rfl

/-- The unit point of `μ_2` has coordinate `1`. -/
theorem muCoordinate_one_mu_two {S : Scheme.{u}} {T : Over S} :
    muCoordinate (1 : T ⟶ (mu S 2).X) = 1 := by
  have e1 := muCoordinate_mul (1 : T ⟶ (mu S 2).X) 1
  have e2 := muCoordinate_pow (1 : T ⟶ (mu S 2).X)
  rw [mul_one] at e1
  rw [sq, ← e1] at e2
  exact e2

/-- The character `μ_2 ⊆ G_m`, a global section of `X^*(μ_2)`. -/
def muTwoChar (U : Scheme.{u}) : (characterSheaf (mu U 2)).1.obj (op (Over.mk (𝟙 U))) :=
  show (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 2)).1 ⟶
      (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 from
  { app _ := AddCommGrpCat.ofHom
      { toFun y := ULift.up (Additive.ofMul (y.down.toMul ≫ muTwoToGm U))
        map_zero' := ULift.ext _ _ (MonObj.one_comp (muTwoToGm U))
        map_add' y z :=
          ULift.ext _ _ (MonObj.mul_comp y.down.toMul z.down.toMul (muTwoToGm U)) }
    naturality _ _ f := AddCommGrpCat.ext fun y => ULift.ext _ _
      (Category.assoc ((Over.forget _).map f.unop) y.down.toMul (muTwoToGm U)) }

/-- Characters, not cocharacters: when `-1 ≠ 1` on `U`, the inclusion `μ_2 ⊆ G_m` is a nonzero
global section of `X^*(μ_2) = Hom(μ_2, G_m)`; the point `-1` of `μ_2` keeps its coordinate.
(Cocharacters `Hom(G_m, μ_2)(U)` vanish over `Spec ℚ`.) -/
theorem characterSheaf_mu_two_nontrivial {U : Scheme.{u}} (h : (-1 : Γ(U, ⊤)) ≠ 1) :
    Nontrivial ((characterSheaf (mu U 2)).1.obj (op (Over.mk (𝟙 U)))) := by
  refine ⟨muTwoChar U, 0, fun h0 => h ?_⟩
  let y : Over.mk (𝟙 U) ⟶ (mu U 2).X := muPoint (Over.mk (𝟙 U)) (-1) (by ring)
  have h1 := congrArg (fun a : (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 2)).1 ⟶
      (Over.forget (Over.mk (𝟙 U))).op ⋙ (pointsSheaf (mu U 0)).1 =>
    (a.app (op (Over.mk (𝟙 (Over.mk (𝟙 U)))))).hom (ULift.up (Additive.ofMul y))) h0
  have h2 : y ≫ muTwoToGm U = (1 : Over.mk (𝟙 U) ⟶ (mu U 2).X) ≫ muTwoToGm U := by
    change ULift.up (Additive.ofMul (y ≫ muTwoToGm U)) = 0 at h1
    rw [MonObj.one_comp]
    exact congrArg (fun x => Additive.toMul (ULift.down x)) h1
  have h3 := congrArg muCoordinate h2
  rw [muCoordinate_muTwoToGm, muCoordinate_muTwoToGm, muCoordinate_one_mu_two] at h3
  exact (muCoordinate_muPoint _ _ _).symm.trans h3

/-- A braided functor keeps every point of a group object squaring to `1`. -/
theorem mapCommGrp_mul_self {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [BraidedCategory C] [CartesianMonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] {G : CommGrp C}
    (hG : ∀ {T : C} (x : T ⟶ G.X), x * x = 1) {T : D} (x : T ⟶ (F.mapCommGrp.obj G).X) :
    x * x = 1 := by
  have h : (𝟙 (F.mapCommGrp.obj G).X * 𝟙 _ : _ ⟶ _) = 1 := by
    have := Functor.map_mul F (𝟙 G.X) (𝟙 G.X)
    rw [hG, Functor.map_one, F.map_id] at this
    exact this.symm
  calc x * x = x ≫ (𝟙 _ * 𝟙 _) := by rw [MonObj.comp_mul, Category.comp_id]
    _ = 1 := by rw [h, MonObj.comp_one]

/-- An isomorphism of group objects keeps every point squaring to `1`. -/
theorem mul_self_of_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {G H : CommGrp C} (e : G ≅ H)
    (hG : ∀ {T : C} (x : T ⟶ G.X), x * x = 1) {T : C} (y : T ⟶ H.X) : y * y = 1 := by
  let g : G.X ≅ H.X := (CommGrp.forget C).mapIso e
  have : IsMonHom g.hom := inferInstanceAs (IsMonHom e.hom.hom.hom.hom)
  have hy : y = (y ≫ g.inv) ≫ g.hom := by rw [Category.assoc, g.inv_hom_id, Category.comp_id]
  rw [hy, ← MonObj.mul_comp, hG, MonObj.one_comp]

/-- The split group `Spec O_S[M]` of a commutative group `M`, as in `mu` and
`splitTorus`. -/
abbrev splitGrp (S : Scheme.{u}) (M : Type) [CommGroup M] : CommGrp (Over S) :=
  (Over.pullback S.toSpecΓ).mapCommGrp.obj
    ⟨(Spec (.of (MonoidAlgebra Γ(S, ⊤) M))).asOver (Spec Γ(S, ⊤))⟩

/-- The value at the grouplike `m` of a `T`-point of `Spec O_S[M]`. -/
def splitCoord {S : Scheme.{u}} {M : Type} [CommGroup M] {T : Over S} (m : M)
    (y : T ⟶ (splitGrp S M).X) : Γ(T.left, ⊤) :=
  (baseChangeHomEquiv (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
    (MonoidAlgebra Γ(S, ⊤) M))) T y).1.hom (MonoidAlgebra.single m 1)

/-- Grouplike coordinates are multiplicative on points (as `muCoordinate_mul`). -/
theorem splitCoord_mul {S : Scheme.{u}} {M : Type} [CommGroup M] {T : Over S} (m : M)
    (y z : T ⟶ (splitGrp S M).X) :
    splitCoord m (y * z) = splitCoord m y * splitCoord m z := by
  let F := Over.pullback S.toSpecΓ
  let A : Over (Spec Γ(S, ⊤)) :=
    (Spec (.of (MonoidAlgebra Γ(S, ⊤) M))).asOver (Spec Γ(S, ⊤))
  have hF {M₁ M₂ : Over (Spec Γ(S, ⊤))} (h : M₁ ⟶ M₂) :
      (F.map h).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ h.left := by
    simp only [F, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hy : (y.left ≫ pullback.fst _ _) ≫ A.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (y.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w y))))
  have hz : (z.left ≫ pullback.fst _ _) ≫ A.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w z))))
  have hW : (lift y z).left ≫ (Functor.LaxMonoidal.μ F A A).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) := by
    apply pullback.hom_ext
    · have h2 : pullback.fst (A ⊗ A).hom S.toSpecΓ ≫ pullback.fst A.hom A.hom =
          (F.map (fst A A)).left ≫ pullback.fst A.hom S.toSpecΓ := (hF (fst A A)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst A.hom S.toSpecΓ)
        (Functor.Monoidal.μ_fst F A A)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst A.hom S.toSpecΓ) (lift_fst y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F A A).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_fst _ _ _).symm)
    · have h2 : pullback.fst (A ⊗ A).hom S.toSpecΓ ≫ pullback.snd A.hom A.hom =
          (F.map (snd A A)).left ≫ pullback.fst A.hom S.toSpecΓ := (hF (snd A A)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst A.hom S.toSpecΓ)
        (Functor.Monoidal.μ_snd F A A)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst A.hom S.toSpecΓ) (lift_snd y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F A A).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_snd _ _ _).symm)
  have key : (y * z).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) ≫ μ[A].left := by
    have e : (y * z).left ≫ pullback.fst A.hom S.toSpecΓ = (lift y z).left ≫
        (Functor.LaxMonoidal.μ F A A).left ≫ (F.map μ[A]).left ≫
          pullback.fst A.hom S.toSpecΓ :=
      (Category.assoc _ _ _).trans (congrArg ((lift y z).left ≫ ·)
        (Category.assoc (Functor.LaxMonoidal.μ F A A).left (F.map μ[A]).left _))
    refine e.trans ?_
    refine (congrArg ((lift y z).left ≫ (Functor.LaxMonoidal.μ F A A).left ≫ ·)
      (hF μ[A])).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ μ[A].left) hW)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  change ((Scheme.ΓSpecIso _).inv ≫ ((y * z).left ≫ pullback.fst _ _).appTop).hom _ =
    ((Scheme.ΓSpecIso _).inv ≫ (y.left ≫ pullback.fst _ _).appTop).hom _ *
    ((Scheme.ΓSpecIso _).inv ≫ (z.left ≫ pullback.fst _ _).appTop).hom _
  rw [key, mul_spec_asOver_spec_left]
  refine (appTop_comul_grouplike (R := Γ(S, ⊤)) (A := MonoidAlgebra Γ(S, ⊤) M) _ _ ?_).trans
    ?_
  · simp
  · erw [pullback.lift_fst, pullback.lift_snd]
    rfl

/-- `μ_2` over `Spec ℚ` is not a torus: after any finite étale surjective base change
`Y' → Spec ℚ`, every point of `μ_2` still squares to `1` and `μ_2` keeps the two points `±1`,
whereas `G_m^0` has one point and `G_m^{n+1}` has the point `2` with `2 * 2 ≠ 1`. -/
theorem not_isTorus_mu_two_rat : ¬ IsTorus (mu (Spec (.of ℚ)) 2) := by
  rintro ⟨Y', f, -, -, hf, n, ⟨e⟩⟩
  obtain ⟨y, -⟩ := hf.surj (Classical.arbitrary (PrimeSpectrum ℚ))
  have : Nonempty (⊤ : Y'.Opens) := ⟨⟨y, trivial⟩⟩
  let φ : ℚ →+* Γ(Y', ⊤) := ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom
  have hq (q : ℚ) (hq : q ≠ 0) : φ q ≠ 0 := (IsUnit.map φ (Ne.isUnit hq)).ne_zero
  let T : Over Y' := Over.mk (𝟙 Y')
  have hsq := fun {T' : Over Y'} (z : T' ⟶ (splitGrp Y' (Multiplicative (Fin n → ℤ))).X) =>
    mul_self_of_iso e (mapCommGrp_mul_self (Over.pullback f) mu_two_mul_self) z
  cases n with
  | zero =>
    have huniq (a b : T ⟶ (splitGrp Y' (Multiplicative (Fin 0 → ℤ))).X) : a = b := by
      apply (baseChangeHomEquiv _ T).injective
      apply Subtype.ext
      apply CommRingCat.hom_ext
      apply MonoidAlgebra.ringHom_ext
      · intro r
        exact (congrArg (fun q => q.hom r) (baseChangeHomEquiv _ T a).2).trans
          (congrArg (fun q => q.hom r) (baseChangeHomEquiv _ T b).2).symm
      · intro m
        rw [Subsingleton.elim m 1, ← MonoidAlgebra.one_def, map_one, map_one]
    let pt (u : Γ(Y', ⊤)) (hu : u ^ 2 = 1) :
        T ⟶ ((Over.pullback f).mapCommGrp.obj (mu (Spec (.of ℚ)) 2)).X :=
      Over.homMk (pullback.lift (muPoint (Over.mk f) u hu).left (𝟙 Y')
        ((Over.w (muPoint (Over.mk f) u hu)).trans (Category.id_comp f).symm))
        (pullback.lift_snd _ _ _)
    let g : ((Over.pullback f).mapCommGrp.obj (mu (Spec (.of ℚ)) 2)).X ≅
        (splitGrp Y' (Multiplicative (Fin 0 → ℤ))).X := (CommGrp.forget (Over Y')).mapIso e
    have hpt : pt 1 (one_pow 2) = pt (-1) (by norm_num) := by
      rw [← Category.comp_id (pt 1 _), ← Category.comp_id (pt (-1) _), ← g.hom_inv_id,
        ← Category.assoc, ← Category.assoc, huniq (pt 1 _ ≫ g.hom) (pt (-1) _ ≫ g.hom)]
    have h1 : (muPoint (Over.mk f) (1 : Γ(Y', ⊤)) (one_pow 2)).left =
        (muPoint (Over.mk f) (-1 : Γ(Y', ⊤)) (by norm_num)).left :=
      (pullback.lift_fst _ _ _).symm.trans
        ((congrArg (fun p => p.left ≫ pullback.fst _ _) hpt).trans (pullback.lift_fst _ _ _))
    have h2 := congrArg muCoordinate (Over.OverMorphism.ext h1)
    rw [muCoordinate_muPoint, muCoordinate_muPoint] at h2
    exact hq 2 two_ne_zero (by rw [map_ofNat]; linear_combination h2)
  | succ n =>
    let u2 : Γ(Y', ⊤)ˣ := (IsUnit.map φ (show IsUnit (2 : ℚ) by norm_num)).unit
    let χ : Multiplicative (Fin (n + 1) → ℤ) →* Γ(Y', ⊤) :=
      (Units.coeHom _).comp ((zpowersHom _ u2).comp
        (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ) 0)))
    let p : T ⟶ (splitGrp Y' (Multiplicative (Fin (n + 1) → ℤ))).X :=
      (baseChangeHomEquiv _ T).symm ⟨CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom
        T.hom.appTop.hom χ fun _ _ => Commute.all _ _), by
          ext r
          simp [MonoidAlgebra.coe_algebraMap]⟩
    let m : Multiplicative (Fin (n + 1) → ℤ) := Multiplicative.ofAdd (Pi.single 0 1)
    have hp : splitCoord m p = φ 2 := by
      unfold splitCoord
      erw [Equiv.apply_symm_apply]
      simp [χ, m, u2]
    have h1 : splitCoord m (1 : T ⟶ _) * splitCoord m 1 = splitCoord m 1 := by
      rw [← splitCoord_mul, mul_one]
    have h2 : splitCoord m (1 : T ⟶ _) = φ 2 * φ 2 := by
      rw [← hsq p, splitCoord_mul, hp]
    rw [h2, ← map_mul, ← map_mul] at h1
    exact hq 12 (by norm_num) (by
      rw [show (12 : ℚ) = 2 * 2 * (2 * 2) - 2 * 2 by norm_num, map_sub, h1, sub_self])

end Oracles

end AlgebraicGeometry.GroupScheme
