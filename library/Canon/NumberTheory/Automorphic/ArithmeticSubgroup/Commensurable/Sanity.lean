import Canon.NumberTheory.Automorphic.ArithmeticSubgroup.Commensurable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Order.IntermediateValue

open scoped ContDiff Manifold Pointwise

namespace Commensurable.Sanity

/-- Congruence modulo `2` on `ℤ`. -/
def modTwo : Setoid ℤ where
  r a b := a ≡ b [ZMOD 2]
  iseqv := ⟨fun _ => Int.ModEq.refl _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- `ZMod 2` classifies the integers modulo congruence mod `2`, through `n ↦ n mod 2`. -/
theorem classifies_intCast_zmod_two : Setoid.Classifies modTwo (Int.cast : ℤ → ZMod 2) :=
  ⟨ZMod.intCast_surjective, Setoid.ext fun a b => by
    rw [Setoid.ker_def]
    exact_mod_cast ZMod.intCast_eq_intCast_iff a b 2⟩

/-- A non-surjective map does not classify, even when its fibres are the classes:
`some : Bool → Option Bool` misses `none`. -/
theorem not_classifies_some : ¬ Setoid.Classifies (⊥ : Setoid Bool) (some : Bool → Option Bool) :=
  fun h => by
    obtain ⟨b, hb⟩ := h.1 none
    exact Option.some_ne_none b hb

/-- A map whose fibres are strictly finer than the classes does not classify: `id` on `Bool`
separates `true` and `false`, which are related by the total relation. -/
theorem not_classifies_id_top : ¬ Setoid.Classifies (⊤ : Setoid Bool) (id : Bool → Bool) :=
  fun h => by
    have h' : Setoid.ker (id : Bool → Bool) true false := by
      rw [h.2, Setoid.top_def]
      trivial
    simp [Setoid.ker_def] at h'

/-- A map whose fibres are strictly coarser than the classes does not classify: the constant map
`Bool → Unit` identifies `true` and `false`, which equality separates. -/
theorem not_classifies_const : ¬ Setoid.Classifies (⊥ : Setoid Bool) (fun _ : Bool => ()) :=
  fun h => by
    have h' : (⊥ : Setoid Bool) true false := by
      rw [← h.2, Setoid.ker_def]
    simp at h'

/-- For nonzero reals `a, b`, the infinite cyclic subgroups `ℤa, ℤb ≤ ℝ` are commensurable
iff `a / b ∈ ℚ^×`. -/
theorem commensurable_zmultiples_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (AddSubgroup.zmultiples a).Commensurable (AddSubgroup.zmultiples b) ↔
      ∃ q : ℚ, (q : ℝ) = a / b := by
  have step : ∀ {x y : ℝ} (q : ℚ), q ≠ 0 → x = q * y →
      (AddSubgroup.zmultiples x).relIndex (AddSubgroup.zmultiples y) ≠ 0 := by
    intro x y q hq hxy
    rw [← AddSubgroup.range_zmultiplesHom y, ← AddSubgroup.index_comap]
    have hle : AddSubgroup.zmultiples q.num ≤
        (AddSubgroup.zmultiples x).comap (zmultiplesHom ℝ y) := by
      rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_comap, zmultiplesHom_apply]
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q.den, ?_⟩
      rw [hxy, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, mul_comm ((q.den : ℤ) : ℝ)]
      congr 1
      exact_mod_cast Rat.mul_den_eq_num q
    intro h0
    have hdvd := AddSubgroup.index_dvd_of_le hle
    rw [h0, Int.index_zmultiples] at hdvd
    exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq) (Nat.eq_zero_of_zero_dvd hdvd)
  constructor
  · intro h
    rcases AddSubgroup.bot_or_exists_ne_zero
        (AddSubgroup.zmultiples a ⊓ AddSubgroup.zmultiples b) with h0 | ⟨x, hx, hx0⟩
    · have : Infinite (AddSubgroup.zmultiples b) :=
        Infinite.of_injective
          (fun k : ℤ => (⟨k • b, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩ :
            AddSubgroup.zmultiples b))
          fun k l hkl => by
            have hv := congrArg Subtype.val hkl
            simp only [zsmul_eq_mul] at hv
            exact_mod_cast mul_right_cancel₀ hb hv
      exact absurd (by rw [← AddSubgroup.inf_relIndex_right, h0, AddSubgroup.relIndex_bot_left,
        Nat.card_eq_zero_of_infinite]) h.1
    · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx.1
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx.2
      have hm0 : (m : ℝ) ≠ 0 := by
        rintro hm0
        apply hx0
        rw [← hm, zsmul_eq_mul, hm0, zero_mul]
      rw [← hk, zsmul_eq_mul, zsmul_eq_mul] at hm
      refine ⟨k / m, ?_⟩
      push_cast
      rw [div_eq_div_iff hm0 hb]
      linarith
  · rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact div_ne_zero ha hb (by rw [← hq, Rat.cast_zero])
    refine ⟨step q hq0 (by rw [hq, div_mul_cancel₀ a hb]), step q⁻¹ (inv_ne_zero hq0) ?_⟩
    rw [Rat.cast_inv, hq, inv_div, div_mul_cancel₀ b ha]

/-- A subgroup is commensurable with itself. -/
theorem commensurable_refl {G : Type*} [Group G] (S : Subgroup G) : S.Commensurable S :=
  Subgroup.Commensurable.refl S

/-- Degenerate non-instance: the trivial subgroup of `ℤ` is not commensurable with `ℤ` (it has
infinite index in `ℤ`). -/
theorem not_commensurable_bot_top : ¬ AddSubgroup.Commensurable (⊥ : AddSubgroup ℤ) ⊤ :=
  fun h => by
    have := h.1
    rw [AddSubgroup.relIndex_top_right, AddSubgroup.index_bot,
      Nat.card_eq_zero_of_infinite] at this
    exact this rfl

section Arithmetic

open Matrix.GeneralLinearGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace M H]
  [LieGroup I ∞ H]

/-- A real Lie group that has an arithmetic subgroup is connected (it is a continuous image of
the connected `G(ℝ)⁺`). -/
theorem connectedSpace_of_isArithmeticSubgroup {Γ : Subgroup H}
    (hΓ : LieGroup.IsArithmeticSubgroup I Γ) : ConnectedSpace H := by
  obtain ⟨n, G, Γ₀, φ, -, hsurj, -, -⟩ := hΓ
  have : ConnectedSpace G.realIdentityComponent :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : G.points ℝ)))
  exact hsurj.connectedSpace (map_continuous φ)

/-- Non-instance: the disconnected Lie group `ℝˣ` has no arithmetic subgroup (not even `{1}`,
which is `GL_1(ℤ) ∩ ℝ_{>0}` mapped by the identity of `GL_1(ℝ)`). -/
theorem not_isArithmeticSubgroup_units_real (Γ : Subgroup ℝˣ) :
    ¬ LieGroup.IsArithmeticSubgroup 𝓘(ℝ, ℝ) Γ := by
  intro h
  have := connectedSpace_of_isArithmeticSubgroup h
  have hpre : IsPreconnected (Set.range ((↑) : ℝˣ → ℝ)) := isPreconnected_range Units.continuous_val
  obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨-1, by simp⟩ ⟨1, by simp⟩
    (show (0 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
  exact u.ne_zero hu

/-- An arithmetic subgroup of a real Lie group is countable. -/
theorem countable_of_isArithmeticSubgroup {Γ : Subgroup H}
    (hΓ : LieGroup.IsArithmeticSubgroup I Γ) : Countable Γ := by
  obtain ⟨n, G, Γ₀, φ, -, -, -, rfl⟩ := hΓ
  have : Countable (GL (Fin n) ℚ) :=
    Function.Injective.countable
      (f := fun g : GL (Fin n) ℚ =>
        (fun i j => (g : Matrix (Fin n) (Fin n) ℚ) i j : Fin n → Fin n → ℚ))
      fun g h hgh => Units.ext (Matrix.ext fun i j => congrFun (congrFun hgh i) j)
  have hc : ((Γ₀.map (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) : Subgroup _) :
      Set (GL (Fin n) ℝ)).Countable := by
    rw [Subgroup.coe_map]
    exact (Set.to_countable _).image _
  have hinj : Function.Injective ((G.points ℝ).subtype.comp G.realIdentityComponent.subtype) := by
    rw [MonoidHom.coe_comp]
    exact (Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _)
  have hK : ((G.infRealIdentityComponent Γ₀ : Subgroup _) :
      Set G.realIdentityComponent).Countable :=
    hc.preimage hinj
  have hΓc : (((G.infRealIdentityComponent Γ₀).map φ.toMonoidHom : Subgroup H) :
      Set H).Countable := by
    rw [Subgroup.coe_map]
    exact hK.image _
  exact hΓc.to_subtype

/-- `G(ℝ)` is closed in `GL_n(ℝ)`: it is the zero locus of polynomials in the entries. -/
theorem isClosed_points_real {n : ℕ} (G : AlgebraicSubgroup n) :
    IsClosed (G.points ℝ : Set (GL (Fin n) ℝ)) := by
  have : (G.points ℝ : Set (GL (Fin n) ℝ)) = ⋂ f ∈ G.equations,
      {g : GL (Fin n) ℝ | MvPolynomial.eval (fun ij : Fin n × Fin n =>
        (g : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) (MvPolynomial.map (algebraMap ℚ ℝ) f) = 0} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    rfl
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq ((MvPolynomial.continuous_eval _).comp
    (continuous_pi fun ij => Units.continuous_val.matrix_elem ij.1 ij.2)) continuous_const

/-- `G(ℝ)⁺` is a closed subspace of `M_n(ℝ) × M_n(ℝ)` through `g ↦ (g, g⁻¹)`. -/
theorem isClosedEmbedding_realIdentityComponent {n : ℕ} (G : AlgebraicSubgroup n) :
    Topology.IsClosedEmbedding (fun k : G.realIdentityComponent =>
      ((((k : G.points ℝ) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ),
        MulOpposite.unop (Units.embedProduct _ ((k : G.points ℝ) : GL (Fin n) ℝ)).2)) :=
  ((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    (Units.isClosedEmbedding_embedProduct.comp
      ((isClosed_points_real G).isClosedEmbedding_subtypeVal.comp
        isClosed_connectedComponent.isClosedEmbedding_subtypeVal))

/-- If `G(ℝ)⁺` maps continuously onto a compact group with compact kernel, then `G(ℝ)⁺` is
compact (open mapping theorem; helper). -/
theorem compactSpace_realIdentityComponent {n : ℕ} (G : AlgebraicSubgroup n) {H : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (φ : G.realIdentityComponent →ₜ* H) (hφ : Function.Surjective φ)
    (hK : IsCompact (φ.toMonoidHom.ker : Set G.realIdentityComponent)) :
    CompactSpace G.realIdentityComponent := by
  have hemb := isClosedEmbedding_realIdentityComponent G
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  have : SigmaCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → ℝ))
  have : LocallyCompactSpace G.realIdentityComponent := hemb.locallyCompactSpace
  have : SigmaCompactSpace G.realIdentityComponent := hemb.sigmaCompactSpace
  have hopen : IsOpenMap φ := φ.toMonoidHom.isOpenMap_of_sigmaCompact hφ φ.continuous
  obtain ⟨V, hVc, hV1⟩ := exists_compact_mem_nhds (1 : G.realIdentityComponent)
  have hcover : (Set.univ : Set H) ⊆
      ⋃ k : G.realIdentityComponent, φ '' ((k * ·) '' interior V) := by
    intro x _
    obtain ⟨k, rfl⟩ := hφ x
    exact Set.mem_iUnion.2 ⟨k, k, ⟨1, mem_interior_iff_mem_nhds.2 hV1, mul_one k⟩, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun k => hopen _ (isOpenMap_mul_left k _ isOpen_interior)) hcover
  refine ⟨(t.isCompact_biUnion fun k _ =>
    (hVc.image (continuous_const_mul k)).mul hK).of_isClosed_subset isClosed_univ ?_⟩
  intro y _
  obtain ⟨k, hk, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (φ y)))
  obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := hy
  refine Set.mem_iUnion₂.2 ⟨k, hk, k * v, ⟨v, interior_subset hv, rfl⟩, (k * v)⁻¹ * y, ?_,
    by group⟩
  change φ ((k * v)⁻¹ * y) = 1
  rw [map_mul, map_inv, ← hyv, inv_mul_cancel]

/-- A compact subset of `GL_n(ℝ)` contains only finitely many integral matrices. -/
theorem finite_integral_of_isCompact {n : ℕ} {C : Set (GL (Fin n) ℝ)} (hC : IsCompact C) :
    {g : GL (Fin n) ℤ | Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g ∈ C}.Finite := by
  let T : Fin n → Fin n → Set ℤ := fun i j =>
    Int.cast ⁻¹' ((fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) i j) '' C)
  have hT : ∀ i j, (T i j).Finite := fun i j => by
    have hc := (hC.image (Units.continuous_val.matrix_elem i j)).compl_mem_cocompact
    have := Filter.mem_cofinite.1 (Int.tendsto_coe_cofinite hc)
    simpa [T, Set.preimage_compl] using this
  refine ((Set.Finite.pi fun i => Set.Finite.pi fun j => hT i j).preimage
    (f := fun g : GL (Fin n) ℤ => fun i j => (g : Matrix (Fin n) (Fin n) ℤ) i j) ?_).subset ?_
  · intro g _ h _ hgh
    exact Units.ext (Matrix.ext fun i j => congrFun (congrFun hgh i) j)
  · intro g hg
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    intro i j
    exact ⟨_, hg, by simp [Matrix.GeneralLinearGroup.map]⟩

/-- An arithmetic `Γ₀` meets a compact `G(ℝ)⁺` in a finite group: `Γ₀ ∩ G(ℤ)` has finite index
in `Γ₀` and only finitely many integral matrices lie in the compact `G(ℝ)⁺`. -/
theorem finite_infRealIdentityComponent {n : ℕ} (G : AlgebraicSubgroup n)
    [CompactSpace G.realIdentityComponent] {Γ₀ : Subgroup (GL (Fin n) ℚ)}
    (hΓ₀ : (G.points ℚ ⊓ integralSubgroup n).relIndex Γ₀ ≠ 0) :
    Finite (G.infRealIdentityComponent Γ₀) := by
  set ι : G.realIdentityComponent →* GL (Fin n) ℝ :=
    (G.points ℝ).subtype.comp G.realIdentityComponent.subtype
  set ψ : GL (Fin n) ℚ →* GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
  have hι : Function.Injective ι :=
    (Subgroup.subtype_injective _).comp (Subgroup.subtype_injective _)
  have hψ : Function.Injective ψ := fun a b h => Units.ext (Matrix.ext fun i j =>
    (algebraMap ℚ ℝ).injective (congrArg (fun g : GL (Fin n) ℝ => (g : Matrix _ _ ℝ) i j) h))
  set Γ₁ := (G.points ℚ ⊓ integralSubgroup n) ⊓ Γ₀
  set Λ := G.infRealIdentityComponent Γ₀
  set Λ₁ := (Γ₁.map ψ).comap ι
  have hΛ₁ : (Λ₁ : Set G.realIdentityComponent).Finite := by
    have hC : IsCompact (Set.range ι) :=
      isCompact_range (continuous_subtype_val.comp continuous_subtype_val)
    refine (((finite_integral_of_isCompact hC).image
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))).preimage hι.injOn).subset ?_
    rintro k ⟨γ, ⟨⟨-, g, rfl⟩, -⟩, hγ⟩
    have hg : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g = ι k := by
      rw [← hγ]
      ext i j
      simp [ψ, Matrix.GeneralLinearGroup.map]
    exact ⟨g, ⟨k, hg.symm⟩, hg⟩
  have hrel : Λ₁.relIndex Λ ≠ 0 := by
    rw [Subgroup.relIndex_comap]
    intro h0
    refine hΓ₀ ?_
    rw [← Subgroup.inf_relIndex_right, ← Subgroup.relIndex_map_map_of_injective _ _ hψ]
    exact Subgroup.relIndex_eq_zero_of_le_right (Subgroup.map_comap_le _ _) h0
  rw [Subgroup.finite_iff_finite_and_finiteIndex (Λ₁.subgroupOf Λ)]
  refine ⟨?_, ⟨hrel⟩⟩
  have : Finite Λ₁ := hΛ₁.to_subtype
  exact Finite.of_injective (fun x : Λ₁.subgroupOf Λ => (⟨x.1.1, x.2⟩ : Λ₁))
    fun x y h => Subtype.ext (Subtype.ext
      (congrArg (fun z : Λ₁ => (z : G.realIdentityComponent)) h))

/-- Every arithmetic subgroup of the compact circle group is finite (a compact `H` forces `G(ℝ)⁺`
compact, since `ker φ` is compact, and a compact set meets `G(ℤ)` in a finite set). The
`C^∞` Lie group structure on `Circle` is a hypothesis: Mathlib's instance is at `ω`. -/
theorem finite_of_isArithmeticSubgroup_circle [LieGroup (𝓡 1) ∞ Circle] {Γ : Subgroup Circle}
    (hΓ : LieGroup.IsArithmeticSubgroup (𝓡 1) Γ) : Finite Γ := by
  obtain ⟨n, G, Γ₀, φ, ⟨-, hcomm⟩, hsurj, hker, rfl⟩ := hΓ
  have := compactSpace_realIdentityComponent G φ hsurj hker
  have := finite_infRealIdentityComponent G hcomm.2
  have hfin : (((G.infRealIdentityComponent Γ₀).map φ.toMonoidHom : Subgroup Circle) :
      Set Circle).Finite := by
    rw [Subgroup.coe_map]
    exact (Set.toFinite _).image _
  exact hfin.to_subtype

/-- The one-point group is a `C^∞` Lie group on the zero-dimensional model `𝓘(ℝ, PUnit)`: every
map into a point is constant. -/
instance lieGroup_punit : LieGroup 𝓘(ℝ, PUnit.{1}) ∞ PUnit.{1} where
  contMDiff_mul := by
    have : (fun p : PUnit.{1} × PUnit.{1} => p.1 * p.2) = fun _ => PUnit.unit := rfl
    rw [this]
    exact contMDiff_const
  contMDiff_inv := by
    have : (fun p : PUnit.{1} => p⁻¹) = fun _ => PUnit.unit := rfl
    rw [this]
    exact contMDiff_const

/-- The algebraic group `GL_0 ⊆ GL_0` over `ℚ`, cut out by no equations. -/
def algebraicSubgroupGLZero : AlgebraicSubgroup 0 where
  equations := ∅
  one_mem _ _ _ := fun f hf => (Set.notMem_empty f hf).elim
  mul_mem _ _ _ _ _ _ _ := fun f hf => (Set.notMem_empty f hf).elim
  inv_mem _ _ _ _ _ := fun f hf => (Set.notMem_empty f hf).elim

/-- Positive instance: the one-point Lie group is an arithmetic subgroup of itself, through
`n = 0`, `G = GL_0` with no equations, `Γ₀ = G(ℚ)` and `φ = 1`. So the definition admits
something and is not the empty predicate. -/
theorem isArithmeticSubgroup_top_punit :
    LieGroup.IsArithmeticSubgroup 𝓘(ℝ, PUnit.{1}) (⊤ : Subgroup PUnit.{1}) := by
  refine ⟨0, algebraicSubgroupGLZero, ⊤, 1,
    ⟨fun _ _ f hf => (Set.notMem_empty f hf).elim, ?_⟩, fun _ => ⟨1, rfl⟩, ?_,
    Subsingleton.elim _ _⟩
  · rw [Subsingleton.elim (algebraicSubgroupGLZero.points ℚ ⊓ integralSubgroup 0) ⊤]
  · exact Set.Subsingleton.isCompact fun x _ y _ => Subsingleton.elim x y

/-- The equations `X₀₀ - X₁₁`, `X₀₁ + X₁₀` and `X₀₀X₁₁ - X₀₁X₁₀ - 1` of `SO(2) ⊆ GL_2`. -/
def so2Equations : Set (MvPolynomial (Fin 2 × Fin 2) ℚ) :=
  open MvPolynomial in
  {X (0, 0) - X (1, 1), X (0, 1) + X (1, 0), X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0) - 1}

/-- A matrix lies in the zero locus of `so2Equations` iff `g₀₀ = g₁₁`, `g₀₁ = -g₁₀` and
`det g = 1`. -/
theorem mem_zeroLocus_so2Equations {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin 2) A) :
    g ∈ zeroLocus so2Equations A ↔
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 - (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 1 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 * (g : Matrix (Fin 2) (Fin 2) A) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) A) 0 1 * (g : Matrix (Fin 2) (Fin 2) A) 1 0 - 1 = 0 := by
  simp only [zeroLocus, so2Equations, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub, map_add, map_mul, map_one,
    MvPolynomial.aeval_X]

/-- The algebraic group `SO(2) ⊆ GL_2` over `ℚ`, cut out by `so2Equations`; the inverse of a
point is its adjugate. -/
def algebraicSubgroupSO2 : AlgebraicSubgroup 2 where
  equations := so2Equations
  one_mem A _ _ := by
    rw [mem_zeroLocus_so2Equations]
    simp
  mul_mem A _ _ {g h} hg hh := by
    rw [mem_zeroLocus_so2Equations] at hg hh ⊢
    obtain ⟨ha, hb, hd⟩ := hg
    obtain ⟨hc, he, hf⟩ := hh
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h : Matrix (Fin 2) (Fin 2) A) 0 0 * ha +
        (g : Matrix (Fin 2) (Fin 2) A) 1 1 * hc + (h : Matrix (Fin 2) (Fin 2) A) 1 0 * hb -
        (g : Matrix (Fin 2) (Fin 2) A) 1 0 * he
    · linear_combination (h : Matrix (Fin 2) (Fin 2) A) 0 1 * ha +
        (h : Matrix (Fin 2) (Fin 2) A) 1 1 * hb + (g : Matrix (Fin 2) (Fin 2) A) 1 0 * hc +
        (g : Matrix (Fin 2) (Fin 2) A) 1 1 * he
    · linear_combination
        ((h : Matrix (Fin 2) (Fin 2) A) 0 0 * (h : Matrix (Fin 2) (Fin 2) A) 1 1 -
          (h : Matrix (Fin 2) (Fin 2) A) 0 1 * (h : Matrix (Fin 2) (Fin 2) A) 1 0) * hd + hf
  inv_mem A _ _ {g} hg := by
    rw [mem_zeroLocus_so2Equations] at hg ⊢
    obtain ⟨ha, hb, hd⟩ := hg
    have hdet : (g : Matrix (Fin 2) (Fin 2) A).det = 1 := by
      rw [Matrix.det_fin_two]
      linear_combination hd
    have hinv : ((g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
        (g : Matrix (Fin 2) (Fin 2) A).adjugate := by
      calc ((g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
          = ((g : Matrix (Fin 2) (Fin 2) A).adjugate * g) * ↑g⁻¹ := by
            rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
        _ = _ := by
            rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [hinv, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination -ha
    · linear_combination -hb
    · linear_combination hd

/-- `z ↦ [[re z, -im z], [im z, re z]]`, the map `Circle → SO(2)(ℝ)`. -/
noncomputable def circleToSO2 (z : Circle) : algebraicSubgroupSO2.points ℝ :=
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]
    exact Circle.normSq_coe z
  ⟨⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re],
    !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re], by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> linarith, by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> linarith⟩, by
    change _ ∈ zeroLocus so2Equations ℝ
    rw [mem_zeroLocus_so2Equations]
    simp
    linarith⟩

/-- `circleToSO2` is continuous. -/
theorem continuous_circleToSO2 : Continuous circleToSO2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _ <;>
    refine continuous_matrix fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp <;> fun_prop

/-- `circleToSO2 1 = 1`. -/
theorem circleToSO2_one : circleToSO2 1 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  simp [circleToSO2, Matrix.one_fin_two]

/-- `g ↦ g₀₀ + g₁₀ i`, the map `SO(2)(ℝ) → Circle`. -/
noncomputable def so2ToCircleFun (g : algebraicSubgroupSO2.points ℝ) : Circle :=
  ⟨(((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I, by
    obtain ⟨ha, hb, hd⟩ := (mem_zeroLocus_so2Equations _).1 g.2
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_add_mul_I, Real.sqrt_eq_one]
    linear_combination hd + ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ha +
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * hb⟩

/-- The value of `so2ToCircleFun` in `ℂ`. -/
@[simp] theorem coe_so2ToCircleFun (g : algebraicSubgroupSO2.points ℝ) :
    (so2ToCircleFun g : ℂ) = (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I :=
  rfl

/-- `g ↦ g₀₀ + g₁₀ i` as a continuous homomorphism `SO(2)(ℝ) → Circle`, inverse to
`circleToSO2`. -/
noncomputable def so2ToCircle : algebraicSubgroupSO2.points ℝ →ₜ* Circle where
  toFun := so2ToCircleFun
  map_one' := by
    ext
    simp
  map_mul' g h := by
    obtain ⟨ha, hb, -⟩ := (mem_zeroLocus_so2Equations _).1 g.2
    apply Circle.ext
    rw [Circle.coe_mul]
    apply Complex.ext <;> simp [Matrix.mul_apply]
    · linear_combination ((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * hb
    · linear_combination -((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ha
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp
      ((Units.continuous_val.matrix_elem 0 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp
        ((Units.continuous_val.matrix_elem 1 0).comp continuous_subtype_val)).mul continuous_const)

/-- The value of `so2ToCircle` in `ℂ`. -/
@[simp] theorem coe_so2ToCircle (g : algebraicSubgroupSO2.points ℝ) :
    (so2ToCircle g : ℂ) = (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I :=
  rfl

/-- `so2ToCircle` is a left inverse of `circleToSO2`. -/
theorem so2ToCircle_circleToSO2 (z : Circle) : so2ToCircle (circleToSO2 z) = z := by
  ext
  simp [circleToSO2]

/-- `so2ToCircle` has trivial kernel: `g₀₀ = 1` and `g₁₀ = 0` force `g = 1` on `SO(2)`. -/
theorem eq_one_of_so2ToCircle_eq_one {g : algebraicSubgroupSO2.points ℝ}
    (h : so2ToCircle g = 1) : g = 1 := by
  obtain ⟨ha, hb, -⟩ := (mem_zeroLocus_so2Equations _).1 g.2
  have h' := congrArg ((↑) : Circle → ℂ) h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact hre
  · linear_combination hb - him
  · exact him
  · linear_combination hre - ha

/-- Positive instance on a non-trivial Lie group: the circle group has an arithmetic subgroup.
Take `G = SO(2) ⊆ GL_2` over `ℚ`; `G(ℝ)⁺ = G(ℝ)` since `G(ℝ)` is the continuous image of the
connected `Circle`, `φ : G(ℝ)⁺ → Circle` is `g ↦ g₀₀ + g₁₀ i` (surjective, trivial kernel) and
`Γ₀ = G(ℚ) ∩ GL_2(ℤ)`. -/
theorem exists_isArithmeticSubgroup_circle :
    ∃ Γ : Subgroup Circle, LieGroup.IsArithmeticSubgroup (𝓡 1) Γ := by
  let φ : algebraicSubgroupSO2.realIdentityComponent →ₜ* Circle :=
    so2ToCircle.comp ⟨algebraicSubgroupSO2.realIdentityComponent.subtype, continuous_subtype_val⟩
  refine ⟨_, 2, algebraicSubgroupSO2, algebraicSubgroupSO2.points ℚ ⊓ integralSubgroup 2, φ,
    ⟨inf_le_left, Subgroup.Commensurable.refl _⟩, fun z => ?_, ?_, rfl⟩
  · have hz : circleToSO2 z ∈ algebraicSubgroupSO2.realIdentityComponent :=
      (isPreconnected_range continuous_circleToSO2).subset_connectedComponent
        ⟨1, circleToSO2_one⟩ ⟨z, rfl⟩
    exact ⟨⟨_, hz⟩, so2ToCircle_circleToSO2 z⟩
  · have h1 : ∀ k ∈ (φ.toMonoidHom.ker : Set algebraicSubgroupSO2.realIdentityComponent),
        k = 1 :=
      fun k hk => Subtype.ext (eq_one_of_so2ToCircle_eq_one hk)
    exact Set.Subsingleton.isCompact fun k hk k' hk' => by rw [h1 k hk, h1 k' hk']

end Arithmetic

end Commensurable.Sanity
