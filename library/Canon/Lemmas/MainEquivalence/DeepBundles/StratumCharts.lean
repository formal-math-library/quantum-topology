import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.CommonPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.InducedZeroSection
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.ParabolicChart
import Canon.Lemmas.MainEquivalence.Truncation.LocalisedCoproducts
import Canon.Lemmas.MainEquivalence.Truncation.SmallCharts
import Canon.MainEquivalence.BoundedPart

/-!
# Contracting charts at a stratum of the stack of bundles

The bundles for a reductive group whose degrees are bounded by a deep type `θ`, and reach the bound
at the simple roots in `J`, are induced from bundles of type `θ` for a Levi subgroup. They are the
zero sections of contracting charts of the stack of bundles, and the isomorphisms between the points
of two zero sections contract to those of bundles for the Levi subgroup.

## Main result

* `HopfAlgebra.CellDatum.exists_isSplitStep`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open MainEquivalence SatakeTheory.Parabolic TensorProduct

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra ClassicalPrestack.ContractingChart.CommonPoint.commRing

section Induced

variable {k : Type u} [Field k] {X M P : Over (Spec (CommRingCat.of k))} [GrpObj M] [GrpObj P]
  [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom] {i : M ⟶ P} [IsMonHom i]

/-- Points under an induced bundle are induced from points under the bundle. -/
private theorem exists_map_comp_eq {E : BunPoint X M} {x : BunPoint X P}
    (f : (inducedFunctor X i).obj E ⟶ x) :
    ∃ (e : BunPoint X M) (ε : E ⟶ e) (χ : (inducedFunctor X i).obj e ⟶ x),
      Function.Bijective χ.map.hom ∧ (inducedFunctor X i).map ε ≫ χ = f := by
  obtain ⟨e, ε, j, hε⟩ := (bunStack X M).exists_lift_iso E f.map
  obtain ⟨χ, hχ, hχ'⟩ := (bunStack X P).exists_factor ((inducedFunctor X i).map ε) f j.inv
    ((Iso.eq_comp_inv j).2 hε.symm)
  exact ⟨e, ε, χ, (congrArg (fun f ↦ Function.Bijective f.hom) hχ).mpr
    (CommAlgCat.algEquivOfIso j).symm.bijective, hχ'⟩

/-- The universal bundle with a given bundle for a retract maps to the bundles that come from the
retract. -/
private theorem nonempty_hom_of_isInitial [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] {r : P ⟶ M} [IsMonHom r] (h : i ≫ r = 𝟙 M)
    {F V : BunPoint X M} {E : StructuredArrow F (inducedFunctor X r)} (hE : Limits.IsInitial E)
    (v : F ⟶ V) : Nonempty (E.right ⟶ (inducedFunctor X i).obj V) := by
  obtain ⟨c, -⟩ := exists_hom_inducedFunctor_self h V
  exact ⟨(hE.to (StructuredArrow.mk (v ≫ c))).right⟩

end Induced

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ}

variable (C J) in
/-- The contracting chart `c` is a localisation of a chart whose zero section is induced from a
localisation, of type `θ`, of the family `a` of bundles for the Levi subgroup. -/
private def IsLeviChart (δ g : ℕ) (θ : b.support → ℤ)
    (a : BunPoint X (leviGroup (innerAction D.torus) l))
    (c : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart) : Prop :=
  ∃ (a' : BunPoint X (leviGroup (innerAction D.torus) l)) (p : a ⟶ a') (s : a.algebra)
    (d : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart)
    (m : d.point ⟶ (inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj a')
    (q : d.point ⟶ c.point) (t : (bunStack X _).p.obj d.point),
    Algebra.FiniteType k a'.algebra ∧ HasLeviType V J δ g θ (restriction C a').family ∧ Epi p ∧
    (∀ {x} (f : a ⟶ x), (∃ f', p ≫ f' = f) ↔ IsUnit (f.map.hom s)) ∧
    Function.Surjective m.map.hom ∧ RingHom.ker m.map.hom = d.zeroIdeal ∧ Epi q ∧
    (∀ {x} (f : d.point ⟶ x), (∃ f', q ≫ f' = f) ↔ IsUnit (((bunStack X _).p.map f).hom t)) ∧
    c.zeroIdeal = d.zeroIdeal.map ((bunStack X _).p.map q).hom

variable (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

include R hψ hδ hJ hJ'

/-- The common points of two charts near families of Levi bundles. -/
private theorem IsLeviChart.exists_krullDim_core_le {θ : b.support → ℤ}
    {a a' y : BunPoint X (leviGroup (innerAction D.torus) l)}
    {c c' : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart}
    (hc : IsLeviChart V C J δ (genus k F) θ a c) (hc' : IsLeviChart V C J δ (genus k F) θ a' c')
    (hy : Algebra.FiniteType k y.algebra) (u : a ⟶ y) (v : a' ⟶ y)
    (h : ∀ {z} (f : a ⟶ z) (g : a' ⟶ z), ∃! t, u ≫ t = f ∧ v ≫ t = g) :
    ∃ p : c.CommonPoint c', ringKrullDim p.core ≤ ringKrullDim y.algebra := by
  obtain ⟨a₁, p, s, d, m, q, t, _, hθ, he, hp, hm, hm', _, hq, hz⟩ := hc
  obtain ⟨a₁', p', s', d', n, q', t', _, hθ', he', hp', hn, hn', _, hq', hz'⟩ := hc'
  let S := bunStack X (leviGroup (innerAction D.torus) l)
  have : Epi (C := S.obj) p := he
  have : Epi (C := S.obj) p' := he'
  obtain ⟨y', u', v', hy', hdim, h'⟩ :=
    ClassicalPrestack.exists_coproduct_away (X := S) hp hp' u v h
  have : Algebra.FiniteType k (BunPoint.algebra y') := hy' hy
  obtain ⟨r, hr⟩ := exists_commonPoint R V hJ hJ' hψ hδ hθ hθ' u' v' h' m hm hm' n hn hn'
  obtain ⟨r', hr'⟩ := r.exists_away hq hq' hz hz'
  exact ⟨r', hr'.trans (hr.trans hdim)⟩

/-- The points on the zero section of a chart near a family of Levi bundles. -/
private theorem exists_forall_lineDegreeLE_iff_map_ne_top :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {a : BunPoint X (leviGroup (innerAction D.torus) l)},
      HasLeviType V J δ (genus k F) θ (restriction C a).family → ∀ {E : Reductions a}
        {d : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart}
        (g : (inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj E.right ≅ d.point),
        (∀ (e : BunPoint X (parabolicGroup (innerAction D.torus) l)) (f : E.right ⟶ e),
          Function.Bijective (algebraMap k e.algebra) → (d.zeroIdeal.map ((bunStack X _).p.map
            (g.inv ≫ (inducedFunctor X (parabolicInclusion _ l)).map f)).hom ≠ ⊤ ↔
              ∃ W, Nonempty ((inducedFunctor X (leviToParabolic _ l)).obj W ⟶ e))) →
        ∀ {x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))},
          Function.Bijective (algebraMap k x.algebra) → ∀ f : d.point ⟶ x,
          (∀ i, (restriction C x).family.LineDegreeLE (V i).c δ (genus k F) (θ i)) →
          ((∀ j ∈ J, ¬ (restriction C x).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) ↔
            d.zeroIdeal.map ((bunStack X _).p.map f).hom ≠ ⊤) := by
  have h₀ := exists_forall_leviPoint_iff V hψ hδ hJ hJ' R
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun θ hθ a ha E d g hg x hx f hdeg ↦ ?_⟩
  obtain ⟨e, ε, χ, hχ, hf⟩ := exists_map_comp_eq (g.hom ≫ f)
  let A := restriction C ((inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).obj e)
  let B := restriction C ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj e)
  have he : Function.Bijective (algebraMap k e.algebra) := by
    have h : χ.map.hom ∘ algebraMap k e.algebra = algebraMap k x.algebra :=
      funext χ.map.hom.commutes
    exact (Function.Bijective.of_comp_iff' hχ _).1 (h ▸ hx)
  have hB (j : b.support) (t : ℤ) : (restriction C x).family.LineDegreeLE (V j).c δ (genus k F) t ↔
      B.family.LineDegreeLE (V j).c δ (genus k F) t :=
    (B.hom (restriction C x) χ).cohomologyLE_iff hχ (V j).isComatrix _ _
  have hA : HasLeviType V J δ (genus k F) θ A.family :=
    ha.of_hom hJ hJ' ((restriction C a).hom A
      (E.hom ≫ (inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).map ε))
  have h := hN θ hθ A B he hA fun i ↦ (hB i _).1 (hdeg i)
  have hf' : (g.inv ≫ (inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).map ε) ≫ χ =
      f := (Category.assoc _ _ _).trans ((congrArg (g.inv ≫ ·) hf).trans (g.inv_hom_id_assoc f))
  simp only [hB]
  rw [h, ← hg e ε he, not_iff_not, ← hf']
  exact (ClassicalPrestack.map_comp_eq_top_iff _ hχ _).symm

variable {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hκ hκχ

/-- The chart at a point of the stratum. -/
private theorem exists_forall_isLeviChart :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
        Function.Bijective (algebraMap k x.algebra) →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C x).family →
        (∀ j ∈ J, ¬ (restriction C x).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∃ V₁ : BunPoint X (leviGroup (innerAction D.torus) l),
          Function.Bijective (algebraMap k V₁.algebra) ∧
          D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) C ψ
            (D.degreeSet V χ (genus k F) J θ d) V₁ ∧
          ∀ {a : BunPoint X (leviGroup (innerAction D.torus) l)}, Algebra.Smooth k a.algebra →
            (bunStack X (leviGroup (innerAction D.torus) l)).HasInfinitesimalLifting a →
            (a ⟶ V₁) →
            ∃ c : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart,
              IsLeviChart V C J δ (genus k F) θ a c ∧ Nonempty (c.point ⟶ x) ∧
              D.HasDegreesLE V κ δ (genus k F) θ d (restriction C c.point).family ∧
              (∃ n, Nonempty (CoordinateSystem k c.base (Fin n))) ∧
              ∀ {y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (f : c.point ⟶ y),
                Function.Bijective (algebraMap k y.algebra) →
                ((∀ j ∈ J, ¬ (restriction C y).family.LineDegreeLE (V j).c δ (genus k F)
                  (θ j - 1)) ↔ c.zeroIdeal.map ((bunStack X _).p.map f).hom ≠ ⊤) := by
  have h₁ := exists_leviPoint V hψ hδ hJ hJ' (R.isReductive b) hκ hκχ
  have h₂ := exists_forall_lineDegreeLE_iff_map_ne_top R V hψ hδ hJ hJ'
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun θ d hθ x hx hxd hxJ ↦ ?_⟩
  have h₁ := hN₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) x hx hxd hxJ
  obtain ⟨V₁, A, hV₁, ⟨t⟩, hpart, hA, hcoh⟩ := h₁
  refine ⟨V₁, hV₁, hpart, fun {a} ha ha' v ↦ ?_⟩
  obtain ⟨n, w, y, hw⟩ := exists_homogeneous_basis (innerAction D.torus)
  have hc (j) : adjointCoact k H (w j) = ∑ i, w i ⊗ₜ FDComod.coeff (adjointComodule k H) w i j :=
    FDComod.coact_basis (adjointComodule k H) w j
  have h₁ := exists_contractingChart (R.isReductive b) v hV₁ A hw hc
    (fun s hs ↦ (hcoh hw hc s hs).1) fun s hs ↦ (hcoh hw hc s hs).2
  obtain ⟨s, hs, hchart⟩ := h₁
  let M := bunStack X (leviGroup (innerAction D.torus) l)
  let S := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))
  have hV₁' : HasLeviType V J δ (genus k F) θ (restriction C V₁).family :=
    hA.of_hom hJ hJ' (A.hom (restriction C V₁) (𝟙 V₁))
  have : Algebra.FiniteType k (M.p.obj a) := inferInstanceAs (Algebra.FiniteType k a.algebra)
  obtain ⟨I, hI⟩ := (isOpenPart_hasLeviType V hJ hJ' C).exists_ideal a
  obtain ⟨s', hs', hvs'⟩ : ∃ s' : a.algebra, s' ∈ I ∧ v.map.hom s' ≠ 0 :=
    (ClassicalPrestack.map_eq_top_iff (X := M) (x := V₁) hV₁ v I).1 ((hI V₁ v).1 hV₁')
  obtain ⟨a', p, hsm, hlift, hpe, hp⟩ : ∃ (a' : BunPoint X (leviGroup (innerAction D.torus) l))
      (p : a ⟶ a'), Algebra.Smooth k a'.algebra ∧ M.HasInfinitesimalLifting a' ∧ Epi p ∧
        ∀ {x} (f : a ⟶ x), (∃ f', p ≫ f' = f) ↔ IsUnit (f.map.hom (s * s')) :=
    ClassicalPrestack.exists_principalPart (X := M) ha ha' (s * s')
  have hp₁ : IsUnit (p.map.hom (s * s')) := (hp p).1 ⟨𝟙 _, Category.comp_id _⟩
  rw [map_mul, IsUnit.mul_iff] at hp₁
  have hθ' : HasLeviType V J δ (genus k F) θ (restriction C a').family :=
    (hI a' p).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs') hp₁.2)
  obtain ⟨v', hv'⟩ := (hp v).2 (by
    have h := hs.mul (ClassicalPrestack.isUnit_of_bijective (X := M) (x := V₁) hV₁ hvs')
    rwa [← map_mul] at h)
  have h₂ := hchart p hp₁.1 hsm hlift
  obtain ⟨E, K, g, q, ⟨hE⟩, hq, hgq, hlast⟩ := h₂
  have h₃ := exists_zeroSection hE g hq hgq fun f he hW ↦ (hlast _ f he).2 hW
  obtain ⟨m, hm, hm'⟩ := h₃
  have h₄ := nonempty_hom_of_isInitial (leviToParabolic_parabolicToLevi _ l) hE v'
  obtain ⟨f₀⟩ := h₄
  have h₅ := (hlast _ f₀ hV₁).2 ⟨V₁, ⟨𝟙 _⟩⟩
  let f := (g.inv ≫ (inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).map f₀) ≫ t
  have ht : Function.Bijective t.map.hom := by
    have h : t.map.hom ∘ algebraMap k V₁.algebra = algebraMap k x.algebra :=
      funext t.map.hom.commutes
    exact (Function.Bijective.of_comp_iff _ hV₁).1 (h ▸ hx)
  have hf : K.zeroIdeal.map (S.p.map f).hom ≠ ⊤ :=
    mt (ClassicalPrestack.map_comp_eq_top_iff _ ht _).1 h₅
  have h₆ := K.exists_small (isOpenPart_hasDegreesLE V hκ (genus k F) θ d) hx f hf hxd
  obtain ⟨c, g', u, hg', hu, hz, hWc, ⟨f', -⟩, hn⟩ := h₆
  refine ⟨c, ⟨a', p, s * s', K, m, g', u, inferInstance, hθ', hpe, hp, hm, hm', hg', hu, hz⟩,
    ⟨f'⟩, hWc, hn, fun {y} e hy ↦ ?_⟩
  have h₇ : K.zeroIdeal.map (S.p.map (g' ≫ e)).hom = c.zeroIdeal.map (S.p.map e).hom := by
    rw [hz]
    exact ClassicalPrestack.map_comp_eq (X := S) g' e _
  exact (hN₂ θ (fun i ↦ (le_max_right _ _).trans (hθ i)) hθ' g hlast hy (g' ≫ e)
    ((isOpenPart_hasDegreesLE V hκ (genus k F) θ d).of_hom e hWc).1).trans
      (iff_of_eq (congrArg (· ≠ ⊤) h₇))

/-- **One step of the exhaustion of the stack of bundles**: the points of degrees `θ` that reach
these degrees at `J` are the zero sections of contracting charts, if `θ` is deep. -/
theorem exists_isSplitStep :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {r' : ℕ} (_ : (bunStack X (leviGroup (innerAction D.torus) l)).IsBoundedPart r'
        (D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) C ψ
          (D.degreeSet V χ (genus k F) J θ d)))
        {U U' : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (bunStack X _).IsOpenPart U → U ≤ U' →
        (∀ e, D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → U' e) →
        (∀ e, Function.Bijective (algebraMap k e.algebra) → U' e → (¬ U e ↔
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family ∧
          ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
        (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsSplitStep r' U U' := by
  have h₀ := exists_forall_isLeviChart R V hψ hδ hJ hJ' hκ hκχ
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun θ d hθ r' ⟨m, a, ha, hdim, hreach⟩ U U' hU hle hW hstep ↦ ⟨hle, ?_⟩⟩
  refine ⟨{c | (U' c.point ∧
    (∀ (y) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map ((bunStack X _).p.map f).hom = ⊤) ∧
    ∃ d, Nonempty (CoordinateSystem k c.base (Fin d))) ∧
    ∃ i, IsLeviChart V C J δ (genus k F) θ (a i) c}, fun c hc ↦ hc.1, fun x hx hx' hUx ↦ ?_, ?_⟩
  · obtain ⟨hxd, hxJ⟩ := (hstep x hx hx').1 hUx
    have h₁ := hN θ d hθ x hx hxd hxJ
    obtain ⟨V₁, hV₁, hpart, hchart⟩ := h₁
    obtain ⟨i, ⟨v⟩⟩ := hreach V₁ hV₁ hpart
    have h₂ := hchart (ha i).1 (ha i).2 v
    obtain ⟨c, hc, f, hcd, hn, hcJ⟩ := h₂
    refine ⟨c, ⟨⟨hW c.point hcd, fun y f ↦ c.iff_of_forall_point hU (fun y f hy ↦ ?_) f, hn⟩, i,
      hc⟩, f⟩
    have hyd := (isOpenPart_hasDegreesLE V hκ (genus k F) θ d).of_hom f hcd
    rw [← not_iff_not, hstep y hy (hW y hyd), and_iff_right hyd, hcJ f hy]
  · rintro c ⟨-, i, hi⟩ c' ⟨-, j, hj⟩
    obtain ⟨y, u, v, hy, hyr, h⟩ := hdim i j
    have h₁ := hi.exists_krullDim_core_le R V hψ hδ hJ hJ' hj hy u v h
    obtain ⟨p, hp⟩ := h₁
    exact ⟨p, hp.trans hyr⟩

end HopfAlgebra.CellDatum


end
