import Canon.Lemmas.OblomkovRozansky.EquivariantCharts
import Canon.Lemmas.OblomkovRozansky.QuotientParity
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.QuasiIso

/-!
# Complexes of equivariant sheaves on the free flag Hilbert scheme

A two-periodic complex of `T_sc`-equivariant quasi-coherent sheaves on the free flag Hilbert scheme,
with a differential of degree `t`, is the same as its sections over the affine charts.

## Main definitions

* `OblomkovRozansky.FreeHilbertComplex n`: the category of these complexes.
* `OblomkovRozansky.FreeHilbertComplex.chartsFunctor`: the sections over the charts, an equivalence.

## Main results

* `OblomkovRozansky.FreeHilbertComplex.quasiIsos_iff`: the quasi-isomorphisms are those of the
  sections over the charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory ComplementaryLemmas

namespace OblomkovRozansky

variable {n : ℕ}

variable (n) in
/-- The two-periodic complexes of `T_sc`-equivariant quasi-coherent sheaves on the free flag Hilbert
scheme, with a differential of degree `t`. -/
abbrev FreeHilbertComplex : Type 1 :=
  PeriodicSheafComplex scalingTorus (freeHilbertOver n) (degreeCharacter n)

namespace FreeHilbertComplex

open PeriodicSheafComplex

variable (M N : FreeHilbertComplex n)

/-- The terms of a complex. -/
def sheaf (i : ZMod 2) : (freeHilbertScheme n).Modules :=
  M.complex.X i

instance (i : ZMod 2) : (M.sheaf i).IsQuasicoherent :=
  M.quasicoherent i

/-- The differential on the sections over the charts. -/
def chartDifferential (i j : ZMod 2) : chartSheaf (M.sheaf i) ⟶ chartSheaf (M.sheaf j) :=
  chartMap (M.complex.d i j)

theorem chartDifferential_chartDifferential (i j k : ZMod 2) (J : ChartSet n) (m) :
    (M.chartDifferential j k).linear J ((M.chartDifferential i j).linear J m) = 0 := by
  have h := congrArg (chartMap (M := M.sheaf i) (N := M.sheaf k)) (M.complex.d_comp_d i j k)
  exact congr(($h).linear J m)

/-- The sections of a complex of sheaves over the charts. -/
def charts : QuotientComplex n :=
  .ofTerms (fun i => equivariantChartSheaf (M.sheaf i) (M.equivariance i)) M.chartDifferential
    M.chartDifferential_chartDifferential fun i j =>
      (hasWeight_degreeCharacter_iff _).1 (M.hasWeight_d i j)

variable {M N}

/-- The components of a map on the sections over the charts. -/
def chartComponent (f : M.complex ⟶ N.complex) (i : ZMod 2) :
    chartSheaf (M.sheaf i) ⟶ chartSheaf (N.sheaf i) :=
  chartMap (f.f i)

theorem chartComponent_chartDifferential (f : M.complex ⟶ N.complex) (i j : ZMod 2) (J : ChartSet n)
    (m) : (chartComponent f j).linear J ((M.chartDifferential i j).linear J m) =
      (N.chartDifferential i j).linear J ((chartComponent f i).linear J m) := by
  have h := congrArg (chartMap (M := M.sheaf i) (N := N.sheaf j)) (f.comm i j).symm
  exact congr(($h).linear J m)

variable (n) in
/-- The sections over the charts, as a functor. -/
def chartsFunctor : FreeHilbertComplex n ⥤ QuotientComplex n where
  obj := charts
  map f :=
    { linear J := LinearMap.piMap fun i => (chartComponent f.hom i).linear J
      map_restrict h m := funext fun i => (chartComponent f.hom i).map_restrict h (m i)
      map_rep J t m := funext fun i => (hasWeight_one_iff_chartRep (E := sheaf _ i)
        (F := sheaf _ i) _).1 (f.hasWeight_f i) J t (m i)
      map_sign J m := funext fun i => map_zsmul ((chartComponent f.hom i).linear J) _ (m i)
      map_differential J m := funext fun i =>
        chartComponent_chartDifferential f.hom (i - 1) i J (m (i - 1)) }

theorem chartMap_injective {E F : (freeHilbertScheme n).Modules} [E.IsQuasicoherent]
    [F.IsQuasicoherent] : Function.Injective (chartMap (M := E) (N := F)) := fun f _ h =>
  (existsUnique_chartMap (chartMap f)).unique rfl h.symm

theorem exists_charts_apply_eq (M : FreeHilbertComplex n) {J : ChartSet n} {i : ZMod 2}
    (x : (chartSheaf (M.sheaf i)).sections J) : ∃ m : M.charts.sections J, m i = x :=
  Function.surjective_eval (β := fun i => (chartSheaf (M.sheaf i)).sections J) i x

instance : (chartsFunctor n).Faithful where
  map_injective {M N f g} h := Hom.ext <| HomologicalComplex.hom_ext _ _ fun i =>
    chartMap_injective (E := M.sheaf i) (F := N.sheaf i) <| QuotientSheaf.Hom.ext <|
      funext fun J => LinearMap.ext fun x => by
        obtain ⟨m, rfl⟩ := M.exists_charts_apply_eq x
        exact congrFun (congr(($h).linear J m)) i

/-- A map of complexes on the charts comes from maps of sheaves. -/
theorem exists_chartMap_eq (φ : M.charts ⟶ N.charts) : ∃ f : ∀ i, M.sheaf i ⟶ N.sheaf i,
    ∀ J m i, (chartMap (f i)).linear J (m i) = φ.linear J m i := by
  obtain ⟨ψ, hψ⟩ := QuotientComplex.exists_linear_apply_eq φ
  choose f hf using fun i =>
    (existsUnique_chartMap (M := M.sheaf i) (N := N.sheaf i) (ψ i)).exists
  exact ⟨f, fun J m i => congr(($(hf i)).linear J (m i)).trans (hψ J m i).symm⟩

instance : (chartsFunctor n).Full where
  map_surjective {M N} φ := by
    obtain ⟨f, hf⟩ := exists_chartMap_eq φ
    refine ⟨⟨⟨f, fun i j hij => ?_⟩, fun i => ?_⟩, ?_⟩
    · refine chartMap_injective (E := M.sheaf i) (F := N.sheaf j) <| QuotientSheaf.Hom.ext <|
        funext fun J => LinearMap.ext fun x => ?_
      obtain rfl : i = j - 1 := eq_sub_of_add_eq hij
      obtain ⟨m, rfl⟩ := M.exists_charts_apply_eq x
      refine (congrArg ((N.chartDifferential (j - 1) j).linear J) (hf J m (j - 1))).trans ?_
      exact (congrFun (φ.map_differential J m) j).symm.trans (hf J _ j).symm
    · refine (hasWeight_one_iff_chartRep (E := M.sheaf i) (F := N.sheaf i) _).2 fun J t x => ?_
      obtain ⟨m, rfl⟩ := M.exists_charts_apply_eq x
      refine (hf J (M.charts.rep J t m) i).trans ((congrFun (φ.map_rep J t m) i).trans ?_)
      exact congrArg (chartRep (N.sheaf i) (N.equivariance i) J t) (hf J m i).symm
    · exact QuotientComplex.Hom.ext <| funext fun J => LinearMap.ext fun m => funext (hf J m)

theorem linear_complex_smul {M N : QuotientSheaf n} (f : M ⟶ N) {J : ChartSet n} (c : ℂ)
    (x : M.sections J) : f.linear J (c • x) = c • f.linear J x :=
  LinearMap.map_smul_of_tower _ _ _

/-- The even and the odd part of a complex on the charts come from equivariant sheaves, and the
differential from maps between these. -/
theorem exists_termSheaves (P : QuotientComplex n) :
    ∃ (E : ZMod 2 → (freeHilbertScheme n).Modules) (_ : ∀ i, (E i).IsQuasicoherent)
      (φ : ∀ i, SheafEquivariance scalingTorus (freeHilbertOver n) (E i)) (d : ∀ i j, E i ⟶ E j)
      (e : ∀ i, (P.term i).toQuotientSheaf ⟶ chartSheaf (E i)),
      (∀ i J, Function.Bijective ((e i).linear J)) ∧
      (∀ i J t x, (e i).linear J ((P.term i).rep J t x) =
        chartRep (E i) (φ i) J t ((e i).linear J x)) ∧
      ∀ i j J x, (chartMap (d i j)).linear J ((e i).linear J x) =
        (e j).linear J ((P.termDifferential i j).linear J x) := by
  choose E hE e using fun i => exists_iso_chartSheaf (P.term i).toQuotientSheaf
  have ⟨e⟩ : Nonempty (∀ i, (P.term i).toQuotientSheaf ≅ chartSheaf (E i)) := ⟨fun i => (e i).some⟩
  choose φ hφ using fun i => exists_chartRep_eq (E i) (P.term i) (e i)
  choose d hd using fun i j =>
    (existsUnique_chartMap ((e i).inv ≫ P.termDifferential i j ≫ (e j).hom)).exists
  have h (i J x) : (e i).inv.linear J ((e i).hom.linear J x) = x :=
    congr(($((e i).hom_inv_id)).linear J x)
  refine ⟨E, hE, φ, d, fun i => (e i).hom, fun i J => Function.bijective_iff_has_inverse.2
    ⟨(e i).inv.linear J, h i J, fun y => congr(($((e i).inv_hom_id)).linear J y)⟩, hφ,
    fun i j J x => ?_⟩
  rw [hd]
  exact congrArg (fun x => (e j).hom.linear J ((P.termDifferential i j).linear J x)) (h i J x)

/-- **Every complex on the charts comes from a complex of sheaves.** -/
theorem exists_iso_charts (P : QuotientComplex n) :
    ∃ M : FreeHilbertComplex n, Nonempty (P ≅ M.charts) := by
  obtain ⟨E, hE, φ, d, e, he, hφ, hd⟩ := exists_termSheaves P
  have ext {i j} {f g : E i ⟶ E j} (h : ∀ J x, (chartMap f).linear J ((e i).linear J x) =
      (chartMap g).linear J ((e i).linear J x)) : f = g :=
    chartMap_injective <| QuotientSheaf.Hom.ext <| funext fun J => LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := (he i J).2 y
      exact h J x
  let M : FreeHilbertComplex n :=
    { complex :=
        { X := E
          d := d
          shape i j h := ext fun J x => by
            rw [hd, P.termDifferential_eq_zero h, map_zero]
            rfl
          d_comp_d' i j k _ _ := ext fun J x => by
            show (chartMap (d j k)).linear J ((chartMap (d i j)).linear J _) = 0
            rw [hd, hd, P.termDifferential_termDifferential, map_zero] }
      quasicoherent := hE
      equivariance := φ
      hasWeight_d i j := (hasWeight_degreeCharacter_iff (E := E i) (F := E j) _).2 fun J t y => by
        obtain ⟨x, rfl⟩ := (he i J).2 y
        refine (congrArg ((chartMap (d i j)).linear J) (hφ i J t x).symm).trans ?_
        refine (hd i j J _).trans ((congrArg ((e j).linear J)
          (P.termDifferential_rep t x)).trans ?_)
        refine (linear_complex_smul (e j) _ _).trans (congrArg _ ((hφ j J t _).trans ?_))
        exact congrArg (chartRep (E j) (φ j) J t) (hd i j J x).symm }
  let f : P ⟶ M.charts :=
    { linear J := LinearMap.pi fun i => (e i).linear J ∘ₗ (P.toTerm i).linear J
      map_restrict {J K} h m := funext fun i =>
        (congrArg ((e i).linear K) ((P.toTerm i).map_restrict h m)).trans ((e i).map_restrict h _)
      map_rep J t m := funext fun i =>
        (congrArg ((e i).linear J) (P.toTerm_rep i t m)).trans (hφ i J t _)
      map_sign J m := funext fun i =>
        (congrArg ((e i).linear J) (P.toTerm_sign i m)).trans (map_zsmul ((e i).linear J) _ _)
      map_differential J m := funext fun i =>
        (congrArg ((e i).linear J) (P.termDifferential_toTerm i m).symm).trans
          (hd (i - 1) i J _).symm }
  have : IsIso f := QuotientComplex.isIso_of_bijective f fun J =>
    (Function.Bijective.piMap fun i => he i J).comp (P.bijective_toTerm J)
  exact ⟨M, ⟨asIso f⟩⟩

instance : (chartsFunctor n).IsEquivalence where
  essSurj := ⟨fun P => by
    obtain ⟨M, ⟨e⟩⟩ := exists_iso_charts P
    exact ⟨M, ⟨e.symm⟩⟩⟩

/-- **Quasi-isomorphisms of complexes of sheaves** are seen on the sections over the charts. -/
theorem quasiIsos_iff (f : M ⟶ N) :
    quasiIsos scalingTorus (freeHilbertOver n) (degreeCharacter n) f ↔
      quotientQuasiIsos n ((chartsFunctor n).map f) := by
  have h (j : ZMod 2) := Scheme.Modules.QuasicoherentCharts.quasiIsoAt_iff_forall_sections
    (X := freeHilbertScheme n) (GluedSpectra.isAffineOpen_chart (quotientRings n))
    exists_mem_openChart (K := M.complex) (L := N.complex) M.quasicoherent N.quasicoherent f.hom
    (j - 1) j (j + 1) (CochainComplex.prev _ j) (CochainComplex.next _ j)
  refine (HomologicalComplex.mem_quasiIso_iff _).trans ((quasiIso_iff _).trans ?_)
  refine (forall_congr' h).trans (forall_comm.trans (forall_congr' fun J => ?_))
  have key := bijective_sumMap_iff (M := fun i => (chartSheaf (M.sheaf i)).sections J)
    (N := fun i => (chartSheaf (N.sheaf i)).sections J)
    (d := fun i j => (M.chartDifferential i j).linear J)
    (e := fun i j => (N.chartDifferential i j).linear J)
    (fun i => (chartComponent f.hom i).linear J)
    (fun m => funext fun i => chartComponent_chartDifferential f.hom (i - 1) i J (m (i - 1)))
  exact key.symm

end FreeHilbertComplex

end OblomkovRozansky
