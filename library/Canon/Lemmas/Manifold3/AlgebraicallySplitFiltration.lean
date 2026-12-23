/-
The filtration of the free module on homology spheres by algebraically split links is decreasing.
-/
import Canon.Manifold3.FiniteType
import Canon.Lemmas.Knot.MeridianInfiniteOrder
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# The filtration by algebraically split links is decreasing

Let `L` be an algebraically split link with unit framings in an integral homology sphere `M`, and
let `M'` be the result of surgery on the last component.  The other components lie in the
complement of the last one and give a link in `M'`.  A class in the abelianised fundamental
group of the complement of two components is trivial as soon as it is trivial in the complement
of each of them, as the meridians have infinite order; so the new link is again algebraically
split with the same framings.  Hence the alternating sum of `L` is the difference of the
alternating sum of `L` without its last component and that of the new link in `M'`.

## Main results

* `Knot.Tube.abelianization_eq_one_of_pair`: the injectivity statement for two components.
* `Manifold3.exists_sub_of_isLinkBracket_succ`: the alternating sum in two stages.
* `Manifold3.antitone_asFiltration`: the filtration `Manifold3.asFiltration R` is decreasing.
-/

open Set unitInterval FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A relation `[p₁] = [p₂] ^ k` between loops in the abelianised fundamental group is carried
by a continuous map `f` to the same relation between the loops `f ∘ p₁` and `f ∘ p₂`. -/
theorem abelianization_fromPath_eq_zpow_of_map (f : C(X, Y)) {x : X} {p₁ p₂ : Path x x} {y : Y}
    {q₁ q₂ : Path y y} (h₁ : ∀ s, q₁ s = f (p₁ s)) (h₂ : ∀ s, q₂ s = f (p₂ s)) {k : ℤ}
    (h : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p₁)) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p₂)) ^ k) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q₁)) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q₂)) ^ k := by
  obtain rfl : y = f x := by simpa using h₁ 0
  obtain rfl : q₁ = p₁.map f.continuous := Path.ext (funext h₁)
  obtain rfl : q₂ = p₂.map f.continuous := Path.ext (funext h₂)
  have h' := congrArg (Abelianization.map (FundamentalGroup.map f x)) h
  rw [map_zpow] at h'
  exact h'

/-- A loop that is trivial in the abelianised fundamental group is carried by a continuous map to
a loop with the same property. -/
theorem abelianization_fromPath_eq_one_of_map (f : C(X, Y)) {x : X} {p : Path x x} {y : Y}
    {q : Path y y} (h : ∀ s, q s = f (p s))
    (h1 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q)) = 1 :=
  (abelianization_fromPath_eq_zpow_of_map f h h (k := 0)
    (h1.trans (zpow_zero _).symm)).trans (zpow_zero _)

/-- In a path-connected space triviality in the abelianised fundamental group depends only on
the free homotopy class, and not on the base point. -/
theorem abelianization_eq_one_of_homotopic [PathConnectedSpace X] {x y : X}
    {g : FundamentalGroup X x} {g' : FundamentalGroup X y} {γ γ' : C(Circle, X)}
    (hg : RepresentsLoop g γ) (hg' : RepresentsLoop g' γ') (hγ : γ.Homotopic γ')
    (h : Abelianization.of g = 1) : Abelianization.of g' = 1 := by
  let p : Path x y := PathConnectedSpace.somePath x y
  rw [RepresentsLoop.map_eq Abelianization.of hg'
    (((representsLoop_mulEquivOfPath_iff p).2 hg).of_homotopic hγ)]
  have h' := congrArg (fundamentalGroupMulEquivOfPath p).abelianizationCongr h
  rwa [map_one, abelianizationCongr_of] at h'

end FundamentalGroup

namespace Knot

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

namespace Link

/-- A point off the `i`-th component lies in the complement of the set `{i}` of components. -/
theorem mem_complementOf_singleton (L : Link (𝓡 3) M n) {i : Fin n} {x : M}
    (hx : x ∈ (Set.range (L i))ᶜ) : x ∈ L.complementOf {i} := by
  rw [mem_complementOf]
  intro k hk t ht
  rw [Finset.mem_singleton] at hk
  exact hx ⟨t, hk ▸ ht⟩

/-- The complement of a set of components, inside the complement of one component in it. -/
def toComplRange (L : Link (𝓡 3) M n) {S : Finset (Fin n)} {i : Fin n} (h : i ∈ S) :
    C(L.complementOf S, ↥(Set.range (L i))ᶜ) where
  toFun x := ⟨x.1, fun ⟨t, ht⟩ => (L.mem_complementOf S x.1).1 x.2 i h t ht⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The complement of one component, as the complement of a one-element set of components. -/
def ofComplRange (L : Link (𝓡 3) M n) (i : Fin n) :
    C(↥(Set.range (L i))ᶜ, L.complementOf {i}) where
  toFun x := ⟨x.1, L.mem_complementOf_singleton x.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

end Link

namespace Tube

variable [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n}

/-- In an oriented integral homology sphere, a class in the abelianised fundamental group of the
complement of two components of a link is trivial as soon as its images in the complements of
the two single components are trivial. -/
theorem abelianization_eq_one_of_pair (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) {a z : Fin n}
    {x : L.complementOf {a, z}} (g : FundamentalGroup (L.complementOf {a, z}) x)
    (ha : Abelianization.of
      (FundamentalGroup.map (L.toComplRange (Finset.mem_insert_self a {z})) x g) = 1)
    (hz : Abelianization.of (FundamentalGroup.map
      (L.toComplRange (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))) x g) = 1) :
    Abelianization.of g = 1 := by
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace (L.complementOf {a, z}) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf _)
  have : PathConnectedSpace ↥(Set.range (L z))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range z)
  have hza : ({a} : Finset (Fin n)) ⊆ {a, z} := by simp
  have hzz : z ∈ ({a, z} : Finset (Fin n)) := by simp
  obtain ⟨μ, hμ⟩ := exists_representsLoop x (T.meridianOf {a, z} z)
  -- filling the solid torus of `z` in, only the meridian dies
  let φ : FundamentalGroup (L.complementOf {a, z}) x →*
      Abelianization (FundamentalGroup (L.complementOf {a, z}) x) ⧸
        Subgroup.zpowers (Abelianization.of μ) :=
    (QuotientGroup.mk' _).comp Abelianization.of
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf hza φ fun i hi hia => by
    obtain rfl : i = z := by simp_all
    exact KillsLoop.of_representsLoop hμ
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))
  have ha' : Abelianization.of (FundamentalGroup.map (L.inclusionOf hza) x g) = 1 := by
    have h := congrArg (Abelianization.map (FundamentalGroup.map (L.ofComplRange a)
      (L.toComplRange (Finset.mem_insert_self a {z}) x))) ha
    rw [map_one, Abelianization.map_of] at h
    refine (congrArg Abelianization.of ?_).trans h
    induction g using Quotient.inductionOn with
    | _ l => rfl
  have hφg : φ g = 1 := by
    rw [← hψ, MonoidHom.comp_apply, ← Abelianization.lift_apply_of ψ, ha', map_one]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 hφg)
  -- the class of the meridian has infinite order in the complement of `z`
  let f := L.toComplRange hzz
  let p : Path (f x) (T.framingBase z) := PathConnectedSpace.somePath _ _
  let e := (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map f x)
  have heμ : Abelianization.of (e μ) = T.meridianHomology z :=
    RepresentsLoop.map_eq Abelianization.of ((representsLoop_mulEquivOfPath_iff p).2 (hμ.map f))
      (representsLoop_fromPath (T.meridianLoop z) _ fun t => Subtype.ext (by
        show T z (0, (Circle.exp (2 * Real.pi * t) : ℂ)) =
          T z (0, Complex.exp (2 * Real.pi * t * Complex.I))
        simp [Circle.coe_exp]))
  have heg : Abelianization.of (e g) = 1 := by
    have h := congrArg (fundamentalGroupMulEquivOfPath p).abelianizationCongr hz
    rw [map_one, abelianizationCongr_of] at h
    exact h
  have h2 := congrArg (Abelianization.map e) hk
  rw [map_zpow, Abelianization.map_of, Abelianization.map_of, heμ, heg] at h2
  obtain rfl : k = 0 :=
    T.zpow_meridianHomology_injective_of_isIntegralHomologySphere hM o z
      (h2.trans (zpow_zero _).symm)
  rw [← hk, zpow_zero]

/-- In an oriented integral homology sphere, a component `b` which is null-homologous in the
complements of two other components `a` and `z` is null-homologous in their common complement:
so is every loop there which runs along `b`. -/
theorem abelianization_component_eq_one_of_pair (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) {a b z : Fin n} (hab : a ≠ b) (hzb : z ≠ b)
    (h1 : Manifold3.linkingHomology L hab = 1) (h2 : Manifold3.linkingHomology L hzb = 1)
    {x : L.complementOf {a, z}} (p : Path x x) (hp : ∀ s, (p s : M) = L b (2 * Real.pi * s)) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  refine T.abelianization_eq_one_of_pair hM o _ ?_ ?_
  · exact abelianization_fromPath_eq_one_of_map (ContinuousMap.id _)
      (p := Manifold3.componentLoop L hab)
      (q := p.map (L.toComplRange (Finset.mem_insert_self a {z})).continuous)
      (fun s => Subtype.ext (hp s)) h1
  · exact abelianization_fromPath_eq_one_of_map (ContinuousMap.id _)
      (p := Manifold3.componentLoop L hzb)
      (q := p.map (L.toComplRange
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))).continuous)
      (fun s => Subtype.ext (hp s)) h2

/-- In an oriented integral homology sphere the framing of a component `a` can be read in the
common complement of `a` and of a component `z` which is unlinked from it. -/
theorem abelianization_parallel_eq_zpow_of_pair (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) {a z : Fin n} (hza : z ≠ a)
    (h : Manifold3.linkingHomology L hza = 1) {k : ℤ} (hk : T.HasFraming a k)
    {x : L.complementOf {a, z}} (par mer : Path x x)
    (hpar : ∀ s, (par s : M) = T a (2 * Real.pi * s, 1))
    (hmer : ∀ s, (mer s : M) = T a (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk par)) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk mer)) ^ k := by
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(Set.range (L z))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range z)
  rw [← map_zpow, ← mul_inv_eq_one, ← map_inv, ← map_mul]
  refine T.abelianization_eq_one_of_pair hM o _ ?_ ?_
  · rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow, mul_inv_eq_one]
    exact abelianization_fromPath_eq_zpow_of_map (ContinuousMap.id _)
      (p₁ := T.parallelLoop a) (p₂ := T.meridianLoop a)
      (q₁ := par.map (L.toComplRange (Finset.mem_insert_self a {z})).continuous)
      (q₂ := mer.map (L.toComplRange (Finset.mem_insert_self a {z})).continuous)
      (fun s => Subtype.ext (hpar s)) (fun s => Subtype.ext (hmer s)) hk
  · have hmem : ∀ q : ℝ × ℂ, T a q ∈ (Set.range (L z))ᶜ := fun q ⟨t, ht⟩ => by
      rw [← T.core z t] at ht
      exact hza (T.injective ht).1
    let F := L.toComplRange
      (Finset.mem_insert_of_mem (s := ({z} : Finset (Fin n))) (b := a)
        (Finset.mem_singleton_self z))
    have hm : FundamentalGroup.map F x (fromPath (Path.Homotopic.Quotient.mk mer)) = 1 := by
      let dp : C(ℂ, ↥(Set.range (L z))ᶜ) := ⟨fun w => ⟨T a (0, w), hmem _⟩,
        ((T.continuous a).comp (by fun_prop)).subtype_mk _⟩
      let el : Path (1 : ℂ) 1 :=
        { toFun := fun s => Complex.exp (2 * Real.pi * s * Complex.I)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      have e1 : F x = dp 1 := Subtype.ext (by
        show (x : M) = T a (0, 1)
        simpa using hmer 0)
      have hh := ((SimplyConnectedSpace.paths_homotopic el (Path.refl 1)).map dp).pathCast e1 e1
      have ea : mer.map F.continuous = (el.map dp.continuous).cast e1 e1 := by
        ext s
        exact hmer s
      have eb : ((Path.refl (1 : ℂ)).map dp.continuous).cast e1 e1 = Path.refl _ := by
        ext s
        exact congrArg Subtype.val e1.symm
      rw [eb, ← ea] at hh
      exact Quotient.sound hh
    rw [map_mul, map_inv, map_zpow, hm, one_zpow, inv_one, mul_one]
    -- the parallel is freely homotopic to the core away from `z`
    obtain ⟨γ₀, hγ₀⟩ := exists_circleMap (Manifold3.componentLoop L hza)
    obtain ⟨γ₁, hγ₁⟩ := exists_circleMap (par.map F.continuous)
    refine abelianization_eq_one_of_homotopic (representsLoop_fromPath _ γ₀ hγ₀)
      (representsLoop_fromPath (par.map F.continuous) γ₁ hγ₁) ?_ h
    refine homotopic_of_square
      ⟨fun q : I × I => ⟨T a (2 * Real.pi * q.2, ((q.1 : ℝ) : ℂ)), hmem _⟩,
        ((T.continuous a).comp (by fun_prop)).subtype_mk _⟩ (fun s => ?_) (fun t => ?_) fun t => ?_
    · apply Subtype.ext
      simpa using (T.periodic a 0 ((s : ℝ) : ℂ)).symm
    · rw [hγ₀]
      apply Subtype.ext
      show L a (2 * Real.pi * t) = T a (2 * Real.pi * t, ((0 : ℝ) : ℂ))
      rw [Complex.ofReal_zero, T.core]
    · rw [hγ₁]
      apply Subtype.ext
      show (par t : M) = T a (2 * Real.pi * t, ((1 : ℝ) : ℂ))
      rw [Complex.ofReal_one, hpar]

end Tube

end Knot

namespace Manifold3

variable {R : Type*} [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- The alternating sum of an algebraically split unit-framed link with `d + 1` components in an
integral homology sphere `M`, in two stages: it is the alternating sum of the link without its
last component minus an alternating sum of an algebraically split unit-framed link with `d`
components in the result `M'` of the surgery on the last component. -/
theorem exists_sub_of_isLinkBracket_succ {L : Knot.Link (𝓡 3) M.carrier (d + 1)} {T : Knot.Tube L}
    (hL : IsAlgebraicallySplit L) (hT : T.HasUnitFraming) {x : HomologySphereClass →₀ R}
    (h : IsLinkBracket R T x) :
    ∃ (x₁ x₂ : HomologySphereClass →₀ R) (L₁ : Knot.Link (𝓡 3) M.carrier d) (T₁ : Knot.Tube L₁)
      (M' : BordismB.ClosedOrientedManifold 3) (L₂ : Knot.Link (𝓡 3) M'.carrier d)
      (T₂ : Knot.Tube L₂),
      IsAlgebraicallySplit L₁ ∧ T₁.HasUnitFraming ∧ IsLinkBracket R T₁ x₁ ∧
      IsAlgebraicallySplit L₂ ∧ T₂.HasUnitFraming ∧ IsLinkBracket R T₂ x₂ ∧ x = x₁ - x₂ := by
  classical
  obtain ⟨hM, hlk⟩ := hL
  obtain ⟨ε, hε⟩ := hT
  obtain ⟨W, hW, hS, hx⟩ := h
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  let T₁ : Knot.Tube (L.sublink Fin.castSuccEmb) :=
    { toFun := fun i => T i.castSucc
      contMDiff' := fun i => T.contMDiff i.castSucc
      periodic' := fun i => T.periodic i.castSucc
      mfderiv_injective' := fun i => T.mfderiv_injective i.castSucc
      injective' := fun _ _ _ _ _ _ h =>
        ⟨Fin.castSucc_injective _ (T.injective h).1, (T.injective h).2⟩
      core' := fun i => T.core i.castSucc }
  -- the stage map
  obtain ⟨j, hjs, hjinj, hstage⟩ := (hS {Fin.last d}).exists_stage
  let V : Set M.carrier := (Clasper.GraphClasper.tubeCores
    fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i)ᶜ
  have hV : ∀ k p, T (Fin.castSuccEmb k) p ∈ V := fun k p hp => by
    obtain ⟨⟨i, hi⟩, t, ht⟩ := mem_iUnion.1 hp
    rw [Finset.mem_singleton] at hi
    exact Fin.castSucc_ne_last k ((T.injective ht).1.symm.trans hi)
  obtain ⟨L₂, T₂, hT₂⟩ := Clasper.exists_tube_comp (N₁ := (W {Fin.last d}).carrier) T
    Fin.castSuccEmb (j := j) (V := V) hV (fun y hy => (hjs y hy).1) hjinj
    fun y hy => (SurgeryData.bijective_mfderiv_of_preservesAt (hjs y hy).2).1
  have hL₂ : ∀ i t, L₂ i t = j (L i.castSucc t) := fun i t => by
    rw [← T₂.core, hT₂, Function.comp_apply, Fin.coe_castSuccEmb, T.core]
  have hXV : ∀ a : Fin d, ∀ y : L.complementOf {a.castSucc, Fin.last d}, (y : M.carrier) ∈ V := by
    intro a y hy
    obtain ⟨⟨i, hi⟩, t, ht⟩ := mem_iUnion.1 hy
    rw [Finset.mem_singleton] at hi
    subst hi
    exact (L.mem_complementOf _ _).1 y.2 _ (by simp) t ((T.core _ t).symm.trans ht)
  have hrange : ∀ (a : Fin d) (y : L.complementOf {a.castSucc, Fin.last d}),
      j y ∈ (Set.range (L₂ a))ᶜ := fun a y ⟨t, ht⟩ => by
    rw [hL₂] at ht
    refine (L.mem_complementOf _ _).1 y.2 _ (Finset.mem_insert_self _ _) t
      (hjinj ?_ (hXV a y) ht)
    rw [← T.core]
    exact hV a _
  let jm : ∀ a : Fin d,
      C(L.complementOf {a.castSucc, Fin.last d}, ↥(Set.range (L₂ a))ᶜ) := fun a =>
    ⟨fun y => ⟨j y, hrange a y⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun y : L.complementOf {a.castSucc, Fin.last d} =>
        (hjs y.1 (hXV a y)).1.continuousAt.comp continuous_subtype_val.continuousAt) _⟩
  refine ⟨∑ s : Finset (Fin d), (-1 : R) ^ s.card •
      Finsupp.single (HomologySphereClass.mk (W (s.map Fin.castSuccEmb)) (hW _)) 1,
    ∑ s : Finset (Fin d), (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk
      (W (insert (Fin.last d) (s.map Fin.castSuccEmb))) (hW _)) 1,
    L.sublink Fin.castSuccEmb, T₁, W {Fin.last d}, L₂, T₂,
    ⟨hM, fun i k hik => hlk i.castSucc k.castSucc ((Fin.castSucc_injective _).ne hik)⟩,
    ⟨fun i => ε i.castSucc, fun i => hε i.castSucc⟩,
    ⟨fun s => W (s.map Fin.castSuccEmb), fun s => hW _, fun s => ?_, rfl⟩,
    ⟨hW _, fun i k hik => ?_⟩, ⟨fun i => ε i.castSucc, fun i => ?_⟩,
    ⟨fun s => W (insert (Fin.last d) (s.map Fin.castSuccEmb)), fun s => hW _, fun s => ?_, rfl⟩,
    ?_⟩
  · -- the surgeries on the sublinks without the last component
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((s.map Fin.castSuccEmb : Finset (Fin (d + 1))) : Type) => T i)
      (Equiv.ofBijective (fun i : ↥s => ⟨i.1.castSucc, Finset.mem_map_of_mem _ i.2⟩)
        ⟨fun a b h => Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val h)),
          fun ⟨c, hc⟩ => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc
            exact ⟨⟨a, ha⟩, rfl⟩⟩)).2 (hS _)
  · -- the new link is algebraically split
    have hmem : ∀ t, L k.castSucc t ∈ L.complementOf {i.castSucc, Fin.last d} := fun t => by
      rw [← T.core]
      refine T.apply_mem_complementOf ?_ _
      simp [hik.symm, Fin.castSucc_ne_last]
    let x₀ : L.complementOf {i.castSucc, Fin.last d} := ⟨L k.castSucc 0, hmem 0⟩
    let core : Path x₀ x₀ :=
      { toFun := fun s => ⟨L k.castSucc (2 * Real.pi * s), hmem _⟩
        continuous_toFun :=
          Continuous.subtype_mk ((L.contMDiff _).continuous.comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simpa [x₀] using L.periodic k.castSucc 0) }
    exact abelianization_fromPath_eq_one_of_map (jm i) (p := core)
      (fun s => Subtype.ext (hL₂ k _))
      (T.abelianization_component_eq_one_of_pair hM M.orientation
        ((Fin.castSucc_injective _).ne hik) (Fin.castSucc_ne_last k).symm (hlk _ _ _)
        (hlk _ _ _) core fun s => rfl)
  · -- the framings do not change
    have hmem : ∀ t, ∀ {w : ℂ}, w ≠ 0 →
        T i.castSucc (t, w) ∈ L.complementOf {i.castSucc, Fin.last d} := fun t w hw =>
      T.apply_mem_complementOf_of_ne_zero _ _ t hw
    let x₀ : L.complementOf {i.castSucc, Fin.last d} :=
      ⟨T i.castSucc (0, 1), hmem 0 one_ne_zero⟩
    let par : Path x₀ x₀ :=
      { toFun := fun s => ⟨T i.castSucc (2 * Real.pi * s, 1), hmem _ one_ne_zero⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous _).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simpa [x₀] using T.periodic i.castSucc 0 1) }
    let mer : Path x₀ x₀ :=
      { toFun := fun s => ⟨T i.castSucc (0, Complex.exp (2 * Real.pi * s * Complex.I)),
          hmem _ (Complex.exp_ne_zero _)⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous _).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simp [x₀, Complex.exp_two_pi_mul_I]) }
    exact abelianization_fromPath_eq_zpow_of_map (jm i) (p₁ := par) (p₂ := mer)
      (fun s => Subtype.ext (congrFun (hT₂ i) _)) (fun s => Subtype.ext (congrFun (hT₂ i) _))
      (T.abelianization_parallel_eq_zpow_of_pair hM M.orientation
        (Fin.castSucc_ne_last i).symm (hlk _ _ _) (hε _) par mer (fun s => rfl) fun s => rfl)
  · -- the surgeries on the sublinks of the new link
    let g : (({Fin.last d} : Finset (Fin (d + 1))) : Type) ⊕ ↥s →
        ((insert (Fin.last d) (s.map Fin.castSuccEmb) : Finset (Fin (d + 1))) : Type) :=
      Sum.elim
        (fun i => ⟨i.1, by rw [Finset.mem_singleton.1 i.2]; exact Finset.mem_insert_self _ _⟩)
        (fun i => ⟨i.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ i.2)⟩)
    have hg : Function.Bijective g := by
      refine ⟨?_, fun c => ?_⟩
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h <;> have h' := congrArg Subtype.val h <;>
          simp only [g, Sum.elim_inl, Sum.elim_inr] at h'
        · exact congrArg Sum.inl (Subtype.ext h')
        · exact absurd (h'.symm.trans (Finset.mem_singleton.1 ha)) (Fin.castSucc_ne_last _)
        · exact absurd (h'.trans (Finset.mem_singleton.1 hb)) (Fin.castSucc_ne_last _)
        · exact congrArg Sum.inr (Subtype.ext (Fin.castSucc_injective _ h'))
      · obtain ⟨c, hc⟩ := c
        rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact ⟨Sum.inl ⟨_, Finset.mem_singleton_self _⟩, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc'
          exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
    rw [show (fun i : ↥s => T₂ i) = fun i : ↥s => j ∘ T i.1.castSucc from
      funext fun i => hT₂ i]
    refine hstage _ ?_
    rw [show Sum.elim (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i)
        (fun i : ↥s => T i.1.castSucc) = fun q => T (g q) from
      funext fun q => by rcases q with q | q <;> rfl]
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((insert (Fin.last d) (s.map Fin.castSuccEmb) : Finset (Fin (d + 1))) :
        Type) => T i) (Equiv.ofBijective g hg)).2 (hS _)
  · rw [hx, Finset.sum_finset_fin_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_map]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        pow_succ, mul_neg_one, neg_smul]

/-- The filtration by algebraically split links is decreasing: the submodule of index `d + 1`
lies in the submodule of index `d`. -/
theorem asFiltration_succ_le (R : Type*) [CommRing R] (d : ℕ) :
    asFiltration R (d + 1) ≤ asFiltration R d := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, L, T, hM, hL, hT, hx⟩
  obtain ⟨x₁, x₂, L₁, T₁, M', L₂, T₂, hL₁, hT₁, hx₁, hL₂, hT₂, hx₂, rfl⟩ :=
    exists_sub_of_isLinkBracket_succ hL hT hx
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨M, L₁, T₁, hM, hL₁, hT₁, hx₁⟩)
    (Submodule.subset_span ⟨M', L₂, T₂, hL₂.1, hL₂, hT₂, hx₂⟩)

/-- The submodules `Manifold3.asFiltration R d` decrease with `d`. -/
theorem antitone_asFiltration (R : Type*) [CommRing R] : Antitone (asFiltration R) :=
  antitone_nat_of_succ_le (asFiltration_succ_le R)

end Manifold3
