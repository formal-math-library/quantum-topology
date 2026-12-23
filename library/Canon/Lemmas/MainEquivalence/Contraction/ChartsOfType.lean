import Canon.Lemmas.MainEquivalence.Contraction.SmallerCharts
import Canon.Lemmas.MainEquivalence.DeepBundles.ZeroSection
import Canon.MainEquivalence.FreeAtlas

/-!
# Contracting charts of bundles of a given type

Let `M` be a subgroup of `P` with a retraction, and `P ⟶ G` a homomorphism. Suppose that over small
smooth charts of the stack of `M`-bundles near a point `V` the universal `P`-bundle gives a
contracting chart of the stack of `G`-bundles. Then there is such a chart near `V`, in a given open
part, whose base is a domain with coordinates and on which a given line has a generator.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.exists_isDomain`
* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.exists_coordinateSystem`
* `MainEquivalence.exists_contractingChart_of_forall`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra ClassicalPrestack.ContractingChart.smooth

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {a x : X.obj}
  (hx : Function.Bijective (algebraMap k (X.p.obj x)))

include hx in
/-- The functions that vanish at a point over the ground field form a prime ideal. -/
theorem isPrime_ker_map (v : a ⟶ x) : (RingHom.ker (X.p.map v).hom).IsPrime := by
  have : IsDomain (X.p.obj x) := (RingEquiv.ofBijective _ hx).symm.toMulEquiv.isDomain
  exact RingHom.ker_isPrime _

namespace HasInfinitesimalLifting

variable [Algebra.Smooth k (X.p.obj a)] (ha : X.HasInfinitesimalLifting a)

include ha hx

/-- A smooth chart may be replaced by its principal open part where a function is invertible that is
not zero at a given point over the ground field. -/
theorem exists_away (v : a ⟶ x) {s : X.p.obj a} (hs : (X.p.map v).hom s ≠ 0) :
    ∃ (b : X.obj) (m : a ⟶ b), Algebra.Smooth k (X.p.obj b) ∧ X.HasInfinitesimalLifting b ∧
      IsUnit ((X.p.map m).hom s) ∧ Nonempty (Localization.Away s ≃ₐ[k] X.p.obj b) ∧
        ∃ v' : b ⟶ x, m ≫ v' = v := by
  let B := Localization.Away s
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) B))
  have := Algebra.Smooth.of_isLocalization_Away (R := X.p.obj a) (A := B) s
  have : Algebra.Smooth k B := .comp k (X.p.obj a) B
  exact ⟨b, m, .of_equiv (CommAlgCat.algEquivOfIso e), ha.of_isLocalization s e hm,
    (exists_comp_eq_iff s e hm m).1 ⟨𝟙 _, Category.comp_id _⟩, ⟨CommAlgCat.algEquivOfIso e⟩,
    (exists_comp_eq_iff s e hm v).2 (isUnit_of_bijective hx hs)⟩

/-- If the chart is integral, the principal open part is integral. -/
theorem exists_away_of_isDomain [IsDomain (X.p.obj a)] (v : a ⟶ x) {s : X.p.obj a}
    (hs : (X.p.map v).hom s ≠ 0) : ∃ (b : X.obj) (m : a ⟶ b), Algebra.Smooth k (X.p.obj b) ∧
      X.HasInfinitesimalLifting b ∧ IsUnit ((X.p.map m).hom s) ∧ IsDomain (X.p.obj b) ∧
        Nonempty (Localization.Away s ≃ₐ[k] X.p.obj b) ∧ ∃ v' : b ⟶ x, m ≫ v' = v := by
  obtain ⟨b, m, hb, hb', hm, ⟨e⟩, hv⟩ := ha.exists_away hx v hs
  have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hs (h ▸ map_zero _))
  exact ⟨b, m, hb, hb', hm, e.symm.toMulEquiv.isDomain, ⟨e⟩, hv⟩

/-- Near a point over the ground field in an open part, a smooth chart may be replaced by an
integral one in this part, where a given function is invertible. -/
theorem exists_isDomain {U : ObjectProperty X.obj} (hU : X.IsOpenPart U) (hUx : U x) (v : a ⟶ x)
    {s : X.p.obj a} (hs : (X.p.map v).hom s ≠ 0) : ∃ (b : X.obj) (m : a ⟶ b),
      Algebra.Smooth k (X.p.obj b) ∧ X.HasInfinitesimalLifting b ∧ U b ∧ IsDomain (X.p.obj b) ∧
        IsUnit ((X.p.map m).hom s) ∧ Nonempty (b ⟶ x) := by
  have := isPrime_ker_map hx v
  have : IsRegularRing (X.p.obj a) := Algebra.Smooth.isRegularRing k _
  have : IsDomain (Localization.AtPrime (RingHom.ker (X.p.map v).hom)) :=
    IsRegularLocalRing.isDomain _
  obtain ⟨t, ht, h⟩ := exists_away_isDomain (RingHom.ker (X.p.map v).hom)
  obtain ⟨b, m, hb, hb', -, ⟨e⟩, v, rfl⟩ := ha.exists_away hx v ht
  have := h (Localization.Away t)
  have : IsDomain (X.p.obj b) := e.symm.toMulEquiv.isDomain
  obtain ⟨I, hI⟩ := hU.exists_ideal b
  obtain ⟨r, hr, hvr⟩ := (map_eq_top_iff hx v I).1 ((hI x v).1 hUx)
  rw [X.p.map_comp] at hs
  have : IsDomain (X.p.obj x) := (RingEquiv.ofBijective _ hx).symm.toMulEquiv.isDomain
  obtain ⟨c, n, hc, hc', hn, hd, -, v, rfl⟩ := hb'.exists_away_of_isDomain hx v
    (s := (X.p.map m).hom s * r) (map_mul (X.p.map v).hom _ r ▸ mul_ne_zero hs hvr)
  rw [map_mul, IsUnit.mul_iff] at hn
  exact ⟨c, m ≫ n, hc, hc', (hI c n).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr)
    hn.2), hd, X.p.map_comp m n ▸ hn.1, ⟨v⟩⟩

/-- Near a point over the ground field, an integral smooth chart may be replaced by one with
coordinates, where a given function is invertible. -/
theorem exists_coordinateSystem [IsDomain (X.p.obj a)] (v : a ⟶ x) {s : X.p.obj a}
    (hs : (X.p.map v).hom s ≠ 0) : ∃ (b : X.obj) (m : a ⟶ b), Algebra.Smooth k (X.p.obj b) ∧
      X.HasInfinitesimalLifting b ∧ IsDomain (X.p.obj b) ∧
      (∃ n, Nonempty (CoordinateSystem k (X.p.obj b) (Fin n))) ∧ IsUnit ((X.p.map m).hom s) ∧
        Nonempty (b ⟶ x) := by
  obtain ⟨b, m, hb, hb', hm, _, -, v, rfl⟩ := ha.exists_away_of_isDomain hx v hs
  have := isPrime_ker_map hx v
  obtain ⟨t, ht, h⟩ := exists_coordinateSystem_away (k := k) (RingHom.ker (X.p.map v).hom)
  obtain ⟨c, n, hc, hc', -, hd, ⟨e⟩, v, rfl⟩ := hb'.exists_away_of_isDomain hx v ht
  obtain ⟨l, ⟨z⟩⟩ := h (Localization.Away t)
  exact ⟨c, m ≫ n, hc, hc', hd, ⟨l, z.nonempty_of_algEquiv e⟩,
    X.p.map_comp m n ▸ hm.map (X.p.map n).hom, ⟨v⟩⟩

end HasInfinitesimalLifting

/-- A line on a contracting chart has a generator near each point of the base. -/
theorem ContractingChart.exists_generator (c : X.ContractingChart) [IsDomain c.base]
    (L : StackLine X) (p : Ideal c.base) [p.IsPrime] : ∃ (ω : L.module c.point), ∃ s ∉ p,
      ∀ {y : X.obj} (m : c.point ⟶ y), IsUnit (c.basePoint m s) →
        Submodule.span (X.p.obj y) {L.map m ω} = ⊤ := by
  obtain ⟨ω, s, hs, h⟩ := c.coordinates.exists_smul_mem_span_singleton p (L.module c.point)
  refine ⟨ω, s, hs, fun {y} m hu ↦ ?_⟩
  rw [eq_top_iff, ← L.span_range_map m, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h y)
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 (Submodule.mem_span_singleton.2
    ⟨(X.p.map m).hom a, ?_⟩)
  rw [← L.map_smul, ha, L.map_smul]
  rfl

end DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

open ClassicalPrestack (map_eq_top_iff isUnit_of_bijective)

variable {k : Type u} [Field k] [IsAlgClosed k] {X P M G : Over (Spec (.of k))} [GrpObj P]
  [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [IsAffineHom P.hom] [Flat P.hom]
  [LocallyOfFinitePresentation P.hom] {i : M ⟶ P} [IsMonHom i]

omit [IsAlgClosed k] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- If no point under a given one lies under the zero section of a contracting chart, then the given
one is outside the zero section. -/
theorem map_zeroIdeal_eq_top {d : (bunStack X G).ContractingChart} {B y : BunPoint X G}
    (hB : ∀ {z : BunPoint X G} (n : d.point ⟶ z),
      d.zeroIdeal ≤ RingHom.ker ((bunStack X G).p.map n).hom → Nonempty (B ⟶ z))
    (hy : ∀ {z : BunPoint X G}, (y ⟶ z) → (B ⟶ z) → Subsingleton z.algebra) (n : d.point ⟶ y) :
    d.zeroIdeal.map ((bunStack X G).p.map n).hom = ⊤ := by
  let I := d.zeroIdeal.map ((bunStack X G).p.map n).hom
  obtain ⟨z, t, e, ht⟩ := (bunStack X G).exists_lift_iso y
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  obtain ⟨u⟩ := hB (n ≫ t) fun r hr ↦ by
    have hr' : Ideal.Quotient.mkₐ k I (((bunStack X G).p.map n).hom r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
    have h := congr($(ht).hom (((bunStack X G).p.map n).hom r))
    exact h.trans ((congrArg e.hom.hom hr').trans (map_zero e.hom.hom))
  have : Subsingleton ((bunStack X G).p.obj z) := hy t u
  exact Ideal.Quotient.subsingleton_iff.1 (CommAlgCat.algEquivOfIso e).toEquiv.subsingleton

/-- **Contracting charts of bundles of a given type**, with coordinates on the base and a generator
of a given line. -/
theorem exists_contractingChart_of_forall (hi : i ≫ π = 𝟙 M) (L : StackLine (bunStack X G))
    {A V : BunPoint X M} [Algebra.Smooth k A.algebra]
    (hA : (bunStack X M).HasInfinitesimalLifting A) (v : A ⟶ V)
    (hV : Function.Bijective (algebraMap k V.algebra)) {U : ObjectProperty (BunPoint X M)}
    (hU : (bunStack X M).IsOpenPart U) (hUV : U V) {s : A.algebra} (hs : IsUnit (v.map.hom s))
    (h : ∀ {B : BunPoint X M} (p : A ⟶ B), IsUnit (p.map.hom s) → Algebra.Smooth k B.algebra →
      (bunStack X M).HasInfinitesimalLifting B →
      ∃ (E : BundlesOfType X π B) (d : (bunStack X G).ContractingChart)
        (g : (inducedFunctor X j).obj E.right ≅ d.point) (q : B.algebra →ₐ[k] d.base),
        Nonempty (IsInitial E) ∧ Function.Bijective q ∧
        (∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
          MvPolynomial.C (q a)) ∧
        ∀ (e : BunPoint X P) (f : E.right ⟶ e), Function.Bijective (algebraMap k e.algebra) →
          (d.zeroIdeal.map ((bunStack X _).p.map (g.inv ≫ (inducedFunctor X j).map f)).hom ≠ ⊤ ↔
            ∃ W, Nonempty ((inducedFunctor X i).obj W ⟶ e))) :
    ∃ (B : BunPoint X M) (_ : Algebra.Smooth k B.algebra) (E : BundlesOfType X π B)
      (d : (bunStack X G).ContractingChart) (g : (inducedFunctor X j).obj E.right ≅ d.point)
      (q : B.algebra →ₐ[k] d.base) (m : ℕ) (_ : CoordinateSystem k d.base (Fin m))
      (ω : L.module d.point), U B ∧ (bunStack X M).HasInfinitesimalLifting B ∧
      Nonempty (B ⟶ V) ∧ Nonempty (IsInitial E) ∧ IsDomain d.base ∧ Function.Bijective q ∧
      (∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
        MvPolynomial.C (q a)) ∧
      Submodule.span ((bunStack X G).p.obj d.point) {ω} = ⊤ ∧
      ∀ {y : BunPoint X G}, (∀ {z : BunPoint X G}, (y ⟶ z) →
        ((inducedFunctor X j).obj ((inducedFunctor X i).obj B) ⟶ z) → Subsingleton z.algebra) →
          ∀ n : d.point ⟶ y, d.zeroIdeal.map ((bunStack X G).p.map n).hom = ⊤ := by
  have hA₀ : Algebra.Smooth k ((bunStack X M).p.obj A) := ‹Algebra.Smooth k A.algebra›
  have : Nontrivial V.algebra := hV.1.nontrivial
  -- an integral chart in `U`
  obtain ⟨B₁, p₁, _, hB₁, hU₁, _, hp₁, ⟨v₁⟩⟩ : ∃ (B : BunPoint X M) (p : A ⟶ B),
      Algebra.Smooth k B.algebra ∧ (bunStack X M).HasInfinitesimalLifting B ∧ U B ∧
      IsDomain B.algebra ∧ IsUnit (p.map.hom s) ∧ Nonempty (B ⟶ V) :=
    hA.exists_isDomain (X := bunStack X M) hV hU hUV v hs.ne_zero
  obtain ⟨E₁, d₁, g₁, q₁, ⟨hE₁⟩, hq₁, hd₁, -⟩ := h p₁ hp₁ ‹_› hB₁
  -- a generator of the line on a smaller chart with coordinates
  let e₁ : B₁.algebra ≃ₐ[k] d₁.base := AlgEquiv.ofBijective q₁ hq₁
  have : IsDomain d₁.base := e₁.symm.toMulEquiv.isDomain B₁.algebra
  have hP : (RingHom.ker v₁.map.hom).IsPrime :=
    ClassicalPrestack.isPrime_ker_map (X := bunStack X M) hV v₁
  obtain ⟨ω, r, hr, hω⟩ := d₁.exists_generator L ((RingHom.ker v₁.map.hom).comap e₁.symm)
  obtain ⟨r, rfl⟩ := e₁.surjective r
  have hs₁ : Algebra.Smooth k ((bunStack X M).p.obj B₁) := ‹_›
  have hD₁ : IsDomain ((bunStack X M).p.obj B₁) := ‹_›
  obtain ⟨B, p, _, hB, _, ⟨m, ⟨x⟩⟩, hp, hv⟩ : ∃ (B : BunPoint X M) (p : B₁ ⟶ B),
      Algebra.Smooth k B.algebra ∧ (bunStack X M).HasInfinitesimalLifting B ∧
      IsDomain B.algebra ∧ (∃ n, Nonempty (CoordinateSystem k B.algebra (Fin n))) ∧
      IsUnit (p.map.hom r) ∧ Nonempty (B ⟶ V) :=
    hB₁.exists_coordinateSystem (X := bunStack X M) hV v₁ fun h ↦
      hr (Ideal.mem_comap.2 ((e₁.symm_apply_apply r).symm ▸ h))
  obtain ⟨E, d, g, q, ⟨hE⟩, hq, hd, hz⟩ := h (p₁ ≫ p) (hp₁.map p.map.hom) ‹_› hB
  let u : E₁ ⟶ (StructuredArrow.map p).obj E := hE₁.to _
  let w : d₁.point ⟶ d.point := g₁.inv ≫ (inducedFunctor X j).map u.right ≫ g.hom
  have hw : d₁.basePoint w (q₁ r) = ((bunStack X G).p.map g.hom).hom
      (E.hom.map.hom (p.map.hom r)) := by
    have h₁ : d₁.coordinates.symm (MvPolynomial.C (q₁ r)) =
        ((bunStack X G).p.map g₁.hom).hom (E₁.hom.map.hom r) :=
      d₁.coordinates.symm_apply_eq.2 (hd₁ r).symm
    have h₂ : E₁.hom.map ≫ u.right.map = p.map ≫ E.hom.map :=
      congrArg BunPoint.Hom.map (StructuredArrow.w u)
    have h₃ : (bunStack X G).p.map g₁.hom ≫ (bunStack X G).p.map w =
        u.right.map ≫ (bunStack X G).p.map g.hom :=
      congrArg (bunStack X G).p.map
        (g₁.hom_inv_id_assoc ((inducedFunctor X j).map u.right ≫ g.hom))
    calc
      _ = ((bunStack X G).p.map w).hom (((bunStack X G).p.map g₁.hom).hom (E₁.hom.map.hom r)) :=
        congrArg ((bunStack X G).p.map w).hom h₁
      _ = ((bunStack X G).p.map g.hom).hom (u.right.map.hom (E₁.hom.map.hom r)) :=
        congr($(h₃).hom (E₁.hom.map.hom r))
      _ = _ := congr(((bunStack X G).p.map g.hom).hom ($(h₂).hom r))
  have hLω := hω w (hw ▸ (hp.map E.hom.map.hom).map ((bunStack X G).p.map g.hom).hom)
  let e : B.algebra ≃ₐ[k] d.base := AlgEquiv.ofBijective q hq
  exact ⟨B, ‹_›, E, d, g, q, m, (x.nonempty_of_algEquiv e).some, L.map w ω, hU.of_hom p hU₁, hB, hv,
    ⟨hE⟩, e.symm.toMulEquiv.isDomain B.algebra, hq, hd, hLω,
      map_zeroIdeal_eq_top (exists_hom_of_zeroIdeal_le hi hE g hq hd hz)⟩

end MainEquivalence

end
