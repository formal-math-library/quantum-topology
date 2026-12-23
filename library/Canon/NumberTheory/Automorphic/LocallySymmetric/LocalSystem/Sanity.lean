import Canon.NumberTheory.Automorphic.LocallySymmetric.LocalSystem

open CategoryTheory TopologicalSpace Opposite IsDedekindDomain

universe w

noncomputable section

namespace LinearAlgebraicGroup

variable {N : ℕ} (G : LinearAlgebraicGroup N) (Γ : Subgroup (G.points ℚ))
  (Kinf : Subgroup (G.points ℝ)) {V : Type} [AddCommGroup V] [DistribMulAction (G.points ℚ) V]

/-- `Γ` acts diagonally: `[γ • v, γxl] = [v, x]` in `𝒱_Γ` (`l ∈ A_G K_∞`).
Catalogue: nt-con-local-system. -/
theorem localSystemSpace_mk_smul (γ : Γ) (v : V) (x l : G.points ℝ)
    (hl : l ∈ G.splitComponent ⊔ Kinf) :
    (Quotient.mk _ (γ • v, G.pointsMap (Algebra.ofId ℚ ℝ) γ * x * l) :
      G.LocalSystemSpace Γ Kinf V) = Quotient.mk _ (v, x) :=
  Eq.symm (Quotient.sound (a := (v, x)) ⟨γ, l, hl, rfl, rfl⟩)

/-- For `Γ = 1` the fibre of `𝒱_Γ` over a point is all of `V`: `[v, x] = [w, x]` forces `v = w`.
Catalogue: nt-con-local-system. -/
theorem localSystemSpace_mk_injective_bot (v w : V) (x : G.points ℝ)
    (h : (Quotient.mk _ (v, x) : G.LocalSystemSpace ⊥ Kinf V) = Quotient.mk _ (w, x)) : v = w := by
  obtain ⟨δ, l, -, h1, -⟩ := Quotient.exact h
  rw [show w = δ • v from h1, Subgroup.smul_def, Subgroup.mem_bot.mp δ.2, one_smul]

/-- The projection `𝒱_Γ → Γ\X` is surjective.
Catalogue: nt-con-local-system. -/
theorem localSystemProj_surjective : Function.Surjective (G.localSystemProj Γ Kinf V) := by
  intro q
  obtain ⟨x, rfl⟩ : ∃ x, (DoubleCoset.mk _ _ x : G.ArithmeticQuotient Γ Kinf) = q :=
    ⟨_, DoubleCoset.out_eq' (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.splitComponent ⊔ Kinf) q⟩
  exact ⟨Quotient.mk _ (0, x), rfl⟩

/-- If the stabiliser `Γ ∩ x(A_G K_∞)x⁻¹` of `x` is trivial, `v ↦ [v, x]` is a bijection from `V`
onto the fibre of `𝒱_Γ → Γ\X` over `Γx`.
Catalogue: nt-con-local-system. -/
theorem localSystemSpace_fibre_bijective (x : G.points ℝ)
    (hx : ∀ γ : Γ, ∀ l ∈ G.splitComponent ⊔ Kinf,
      G.pointsMap (Algebra.ofId ℚ ℝ) γ * x * l = x → γ = 1) :
    Function.Bijective fun v : V => (⟨Quotient.mk _ (v, x), rfl⟩ :
      {p : G.LocalSystemSpace Γ Kinf V // G.localSystemProj Γ Kinf V p =
        DoubleCoset.mk (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.splitComponent ⊔ Kinf) x}) := by
  refine ⟨fun v w h => ?_, fun ⟨p, hp⟩ => ?_⟩
  · have h' : (Quotient.mk _ (v, x) : G.LocalSystemSpace Γ Kinf V) = Quotient.mk _ (w, x) :=
      congrArg Subtype.val h
    obtain ⟨δ, l, hl, h1, h2⟩ := Quotient.exact h'
    rw [show w = δ • v from h1, hx δ l hl h2.symm, one_smul]
  · obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep p
    have hp' : (DoubleCoset.mk _ _ y : G.ArithmeticQuotient Γ Kinf) = DoubleCoset.mk _ _ x := hp
    obtain ⟨_, ⟨γ, hγ, rfl⟩, l, hl, e⟩ := (DoubleCoset.eq _ _ _ _).1 hp'
    exact ⟨(⟨γ, hγ⟩ : Γ) • v, Subtype.ext (Eq.symm (Quotient.sound (a := (v, y))
      ⟨⟨γ, hγ⟩, l, hl, rfl, e⟩))⟩

/-- A constant function `v` is a section over a nonempty `U` iff `v` is `Γ`-invariant.
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
theorem const_mem_localSystemSections_iff (U : Opens (TopCat.of (G.ArithmeticQuotient Γ Kinf)))
    (u : G.ArithmeticQuotient Γ Kinf) (hu : u ∈ U) (v : V) :
    (fun _ => v) ∈ G.localSystemSections Γ Kinf V U ↔ ∀ γ : Γ, γ • v = v := by
  refine ⟨fun h γ => ?_, fun h => ⟨fun _ _ γ _ _ _ => (h γ).symm, IsLocallyConstant.const v⟩⟩
  obtain ⟨h1, -⟩ := h
  have hx : (DoubleCoset.mk (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.splitComponent ⊔ Kinf)
      (Quotient.out u) : G.ArithmeticQuotient Γ Kinf) ∈ U := by
    rw [DoubleCoset.out_eq']; exact hu
  have e : (DoubleCoset.mk (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.splitComponent ⊔ Kinf)
      (Quotient.out u) : G.ArithmeticQuotient Γ Kinf) = DoubleCoset.mk _ _
        (G.pointsMap (Algebra.ofId ℚ ℝ) γ * Quotient.out u * 1) :=
    (DoubleCoset.eq _ _ _ _).2 ⟨_, Subgroup.mem_map_of_mem _ γ.2, 1, one_mem _, rfl⟩
  have hx' : (DoubleCoset.mk _ _ (G.pointsMap (Algebra.ofId ℚ ℝ) γ * Quotient.out u * 1) :
      G.ArithmeticQuotient Γ Kinf) ∈ U := by rw [← e]; exact hx
  exact (h1 ⟨_, hx⟩ ⟨_, hx'⟩ γ 1 (one_mem _) rfl).symm

/-- A section `f` over `U` is a section of `𝒱_Γ → Γ\X` over `U`: `Γx ↦ [f(x), x]` is well defined.
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
theorem localSystemSections_isSection (U : Opens (TopCat.of (G.ArithmeticQuotient Γ Kinf)))
    (f : G.localSystemSections Γ Kinf V U) :
    ∃ s : U → G.LocalSystemSpace Γ Kinf V, (∀ u, G.localSystemProj Γ Kinf V (s u) = u) ∧
      ∀ y, s ⟨_, y.2⟩ = Quotient.mk _ (f.1 y, y.1) := by
  have hx : ∀ u : U, (DoubleCoset.mk (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ)))
      (G.splitComponent ⊔ Kinf) (Quotient.out u.1) : G.ArithmeticQuotient Γ Kinf) ∈ U :=
    fun u => by rw [DoubleCoset.out_eq']; exact u.2
  refine ⟨fun u => Quotient.mk _ (f.1 ⟨_, hx u⟩, Quotient.out u.1),
    fun u => DoubleCoset.out_eq' _ _ u.1, fun y => ?_⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, l, hl, e⟩ := (DoubleCoset.eq _ _ _ _).1 (DoubleCoset.out_eq'
    (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.splitComponent ⊔ Kinf) (DoubleCoset.mk _ _ y.1))
  exact Quotient.sound ⟨⟨γ, hγ⟩, l, hl, f.2.1 ⟨_, hx ⟨_, y.2⟩⟩ y ⟨γ, hγ⟩ l hl e, e⟩

/-- The presheaf `U ↦ 𝒱|U` on `Γ\X` is a sheaf (gluing is pointwise; equivariance only relates
points over the same point of `Γ\X`; local constancy is local).
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
theorem localSystemPresheaf_isSheaf : (G.localSystemPresheaf Γ Kinf V).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let π : G.points ℝ → G.ArithmeticQuotient Γ Kinf :=
    DoubleCoset.mk (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.splitComponent ⊔ Kinf)
  have hc : ∀ (y : G.points ℝ) i j (hi : π y ∈ U i) (hj : π y ∈ U j),
      (sf i).1 ⟨y, hi⟩ = (sf j).1 ⟨y, hj⟩ := fun y i j hi hj =>
    congrArg (fun s : G.localSystemSections Γ Kinf V (U i ⊓ U j) =>
      s.1 ⟨y, (Opens.mem_inf (α := G.ArithmeticQuotient Γ Kinf)).2 ⟨hi, hj⟩⟩)
      (hsf i j)
  have hcov : ∀ y : {y // π y ∈ iSup U}, ∃ i, π y.1 ∈ U i := fun y => Opens.mem_iSup.1 y.2
  choose idx hidx using hcov
  let s : {y // π y ∈ iSup U} → V := fun y => (sf (idx y)).1 ⟨y.1, hidx y⟩
  have hs : ∀ y i (hi : π y.1 ∈ U i), s y = (sf i).1 ⟨y.1, hi⟩ :=
    fun y i hi => hc y.1 (idx y) i (hidx y) hi
  have hmem : s ∈ G.localSystemSections Γ Kinf V (iSup U) := by
    refine ⟨fun y y' γ l hl e => ?_, ?_⟩
    · have hπ : π y.1 = π y'.1 :=
        (DoubleCoset.eq _ _ _ _).2 ⟨_, Subgroup.mem_map_of_mem _ γ.2, l, hl, e⟩
      have hy : π y.1 ∈ U (idx y') := by rw [hπ]; exact hidx y'
      rw [hs y (idx y') hy]
      exact (sf (idx y')).2.1 ⟨y.1, hy⟩ ⟨y'.1, hidx y'⟩ γ l hl e
    · rw [IsLocallyConstant.iff_exists_open]
      intro y
      have hopen : IsOpen {z : G.points ℝ | π z ∈ U (idx y)} :=
        (U (idx y)).isOpen.preimage continuous_quot_mk
      obtain ⟨A, hA, hyA, hAc⟩ :=
        (IsLocallyConstant.iff_exists_open _).1 (sf (idx y)).2.2 ⟨y.1, hidx y⟩
      obtain ⟨t, ht, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hA
      refine ⟨{z | z.1 ∈ t ∧ π z.1 ∈ U (idx y)},
        (ht.inter hopen).preimage continuous_subtype_val, ⟨hyA, hidx y⟩, fun z hz => ?_⟩
      rw [hs z (idx y) hz.2]
      exact hAc ⟨z.1, hz.2⟩ hz.1
  refine ⟨⟨s, hmem⟩, fun i => Subtype.ext (funext fun z => hs ⟨z.1, le_iSup U i z.2⟩ i z.2),
    fun s' hs' => Subtype.ext (funext fun y => ?_)⟩
  exact congrArg (fun t : G.localSystemSections Γ Kinf V (U (idx y)) =>
    t.1 ⟨y.1, hidx y⟩) (hs' (idx y))

/-- The global sections of the sheaf `𝒱` (`localSystemSheaf`) are `localSystemSections ⊤`, the
`Γ`-equivariant locally constant functions on `G(ℝ)`: sheafifying changes nothing.
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
theorem localSystemSections_addEquiv :
    Nonempty (G.localSystemSections Γ Kinf V ⊤ ≃+
      (G.localSystemSheaf Γ Kinf V).presheaf.obj (op ⊤)) := by
  have := isIso_toSheafify (Opens.grothendieckTopology _)
    (localSystemPresheaf_isSheaf G Γ Kinf (V := V))
  exact ⟨((asIso (toSheafify (Opens.grothendieckTopology _)
    (G.localSystemPresheaf Γ Kinf V))).app (op ⊤)).addCommGroupIsoToAddEquiv⟩

/-- Over the empty open there is exactly one section (the empty function).
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
theorem localSystemSections_bot_subsingleton :
    Subsingleton (G.localSystemSections Γ Kinf V ⊥) :=
  ⟨fun _ _ => Subtype.ext (funext fun y =>
    ((Opens.mem_bot (α := G.ArithmeticQuotient Γ Kinf)).1 y.2).elim)⟩

/-- `H^0(Γ\X, 𝒱)` is the group of global sections of the sheaf `𝒱` (degree normalisation), as
abelian groups.
Catalogue: nt-not-cohomology-h-x-of-a-locally-symmetric-space-with-local-syste. -/
theorem localSystemCohomology_zero [HasExt.{w} (Sheaf (Opens.grothendieckTopology
      (TopCat.of (G.ArithmeticQuotient Γ Kinf))) AddCommGrpCat.{0})] :
    Nonempty (G.localSystemCohomology Γ Kinf V 0 ≃+
      (G.localSystemSheaf Γ Kinf V).presheaf.obj (op ⊤)) :=
  ⟨Sheaf.H.equiv₀ _ Limits.isTerminalTop⟩

/-- For `V = 0` every `H^n(Γ\X, 𝒱)` vanishes: the coefficients are `V`, not a fixed group.
Catalogue: nt-not-cohomology-h-x-of-a-locally-symmetric-space-with-local-syste. -/
theorem localSystemCohomology_subsingleton [Subsingleton V] [HasExt.{w} (Sheaf
      (Opens.grothendieckTopology (TopCat.of (G.ArithmeticQuotient Γ Kinf))) AddCommGrpCat.{0})]
    (n : ℕ) : Subsingleton (G.localSystemCohomology Γ Kinf V n) := by
  apply Sheaf.subsingleton_H_of_isZero
  apply Functor.map_isZero
  exact Functor.isZero _ fun U => @AddCommGrpCat.isZero_of_subsingleton _
    (show Subsingleton (G.localSystemSections Γ Kinf V U.unop) from inferInstance)

variable {K K' : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))} (g : G.points (FiniteAdeleRing ℤ ℚ))

/-- `θ : 𝒱_{K'} → T_g^*𝒱_K` is surjective.
Catalogue: nt-con-lift-of-a-hecke-correspondence-to-local-systems. -/
theorem heckeLift_surjective (h : K' ≤ K.map (MulAut.conj g).toMonoidHom) :
    Function.Surjective (G.heckeLift Kinf V g h) := by
  rintro ⟨⟨p, z⟩, hp⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep p
  obtain ⟨b, rfl⟩ := Quotient.exists_rep z
  have hp' : (DoubleCoset.mk _ _ a.2 : G.ShimuraManifold Kinf K) =
      DoubleCoset.mk _ _ (b * (1, g)) := hp
  obtain ⟨_, ⟨δ, rfl⟩, k, hk, hb⟩ := (DoubleCoset.eq _ _ _ _).1 hp'
  exact ⟨Quotient.mk _ (δ • a.1, b), Subtype.ext (Prod.ext (Eq.symm (Quotient.sound
    (s := DoubleCoset.twistedSetoid V G.diagonal ((G.splitComponent ⊔ Kinf).prod K))
    (a := a) (b := (δ • a.1, b * (1, g))) ⟨δ, k, hk, rfl, hb⟩)) rfl)⟩

/-- For `g = 1`, `K' = K`, `θ` is injective (it is the identity of `𝒱_K` over `Sh_K`).
Catalogue: nt-con-lift-of-a-hecke-correspondence-to-local-systems. -/
theorem heckeLift_injective_one
    (h : K ≤ K.map (MulAut.conj (1 : G.points (FiniteAdeleRing ℤ ℚ))).toMonoidHom) :
    Function.Injective (G.heckeLift Kinf V 1 h) := by
  intro p q hpq
  obtain ⟨a, rfl⟩ := Quotient.exists_rep p
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  have e : (Quotient.mk _ (a.1, a.2 * 1) : G.AdelicLocalSystemSpace Kinf V K) =
      Quotient.mk _ (b.1, b.2 * 1) := congrArg (fun r => r.1.1) hpq
  rwa [mul_one, mul_one] at e

/-- `θ` is a map over `Sh_{K'}`: its second component is the projection `𝒱_{K'} → Sh_{K'}`, so
the continuous map `θ` is a morphism of local systems over `Sh_{K'}`.
Catalogue: nt-con-lift-of-a-hecke-correspondence-to-local-systems. -/
theorem heckeLift_snd (h : K' ≤ K.map (MulAut.conj g).toMonoidHom)
    (p : G.AdelicLocalSystemSpace Kinf V K') :
    (G.heckeLift Kinf V g h p).1.2 = G.adelicLocalSystemProj Kinf V K' p := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep p
  rfl

/-- `G(ℚ)` acts diagonally: `[δ • v, (δ, δ) y l] = [v, y]` in `𝒱_K` (`l ∈ A_G K_∞ × K`).
Catalogue: nt-con-the-adelic-local-system-k. -/
theorem adelicLocalSystemSpace_mk_smul (δ : G.points ℚ) (v : V)
    (y l : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ))
    (hl : l ∈ (G.splitComponent ⊔ Kinf).prod K) :
    (Quotient.mk _ (δ • v, G.diagonal δ * y * l) : G.AdelicLocalSystemSpace Kinf V K) =
      Quotient.mk _ (v, y) :=
  Eq.symm (Quotient.sound (a := (v, y)) ⟨δ, l, hl, rfl, rfl⟩)

/-- The projection `𝒱_K → Sh_K` is surjective.
Catalogue: nt-con-the-adelic-local-system-k. -/
theorem adelicLocalSystemProj_surjective :
    Function.Surjective (G.adelicLocalSystemProj Kinf V K) := by
  intro q
  obtain ⟨y, rfl⟩ : ∃ y, (DoubleCoset.mk _ _ y : G.ShimuraManifold Kinf K) = q :=
    ⟨_, DoubleCoset.out_eq' G.diagonal.range ((G.splitComponent ⊔ Kinf).prod K) q⟩
  exact ⟨Quotient.mk _ (0, y), rfl⟩

/-- If the stabiliser of `y` in `G(ℚ)` is trivial (`(δ, δ) y l = y` with `l ∈ A_G K_∞ × K` forces
`δ = 1`), `v ↦ [v, y]` is a bijection from `V` onto the fibre of `𝒱_K → Sh_K` over `[y]`.
Catalogue: nt-con-the-adelic-local-system-k. -/
theorem adelicLocalSystemSpace_fibre_bijective
    (y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ))
    (hy : ∀ δ : G.points ℚ, ∀ l ∈ (G.splitComponent ⊔ Kinf).prod K,
      G.diagonal δ * y * l = y → δ = 1) :
    Function.Bijective fun v : V => (⟨Quotient.mk _ (v, y), rfl⟩ :
      {p : G.AdelicLocalSystemSpace Kinf V K // G.adelicLocalSystemProj Kinf V K p =
        DoubleCoset.mk G.diagonal.range ((G.splitComponent ⊔ Kinf).prod K) y}) := by
  refine ⟨fun v w h => ?_, fun ⟨p, hp⟩ => ?_⟩
  · have h' : (Quotient.mk _ (v, y) : G.AdelicLocalSystemSpace Kinf V K) =
        Quotient.mk _ (w, y) := congrArg Subtype.val h
    obtain ⟨δ, l, hl, h1, h2⟩ := Quotient.exact h'
    rw [show w = δ • v from h1, hy δ l hl h2.symm, one_smul]
  · obtain ⟨⟨v, z⟩, rfl⟩ := Quotient.exists_rep p
    have hp' : (DoubleCoset.mk _ _ z : G.ShimuraManifold Kinf K) = DoubleCoset.mk _ _ y := hp
    obtain ⟨_, ⟨δ, rfl⟩, l, hl, e⟩ := (DoubleCoset.eq _ _ _ _).1 hp'
    exact ⟨δ • v, Subtype.ext (Eq.symm (Quotient.sound (a := (v, z)) ⟨δ, l, hl, rfl, e⟩))⟩

/-- The presheaf `U ↦ 𝒱_K|U` on `Sh_K` is a sheaf (gluing is pointwise; equivariance only relates
points over the same point of `Sh_K`; local constancy is local).
Catalogue: nt-con-the-adelic-local-system-k. -/
theorem adelicLocalSystemPresheaf_isSheaf :
    (G.adelicLocalSystemPresheaf Kinf V K).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let π : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ) → G.ShimuraManifold Kinf K :=
    DoubleCoset.mk G.diagonal.range ((G.splitComponent ⊔ Kinf).prod K)
  have hc : ∀ (y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ)) i j (hi : π y ∈ U i)
      (hj : π y ∈ U j), (sf i).1 ⟨y, hi⟩ = (sf j).1 ⟨y, hj⟩ := fun y i j hi hj =>
    congrArg (fun s : G.adelicLocalSystemSectionsOn Kinf V K (U i ⊓ U j) =>
      s.1 ⟨y, (Opens.mem_inf (α := G.ShimuraManifold Kinf K)).2 ⟨hi, hj⟩⟩)
      (hsf i j)
  have hcov : ∀ y : {y // π y ∈ iSup U}, ∃ i, π y.1 ∈ U i := fun y => Opens.mem_iSup.1 y.2
  choose idx hidx using hcov
  let s : {y // π y ∈ iSup U} → V := fun y => (sf (idx y)).1 ⟨y.1, hidx y⟩
  have hs : ∀ y i (hi : π y.1 ∈ U i), s y = (sf i).1 ⟨y.1, hi⟩ :=
    fun y i hi => hc y.1 (idx y) i (hidx y) hi
  have hmem : s ∈ G.adelicLocalSystemSectionsOn Kinf V K (iSup U) := by
    refine ⟨fun y y' δ l hl e => ?_, ?_⟩
    · have hπ : π y.1 = π y'.1 := (DoubleCoset.eq _ _ _ _).2 ⟨_, ⟨δ, rfl⟩, l, hl, e⟩
      have hy : π y.1 ∈ U (idx y') := by rw [hπ]; exact hidx y'
      rw [hs y (idx y') hy]
      exact (sf (idx y')).2.1 ⟨y.1, hy⟩ ⟨y'.1, hidx y'⟩ δ l hl e
    · rw [IsLocallyConstant.iff_exists_open]
      intro y
      have hopen : IsOpen {z : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ) | π z ∈ U (idx y)} :=
        (U (idx y)).isOpen.preimage continuous_quot_mk
      obtain ⟨A, hA, hyA, hAc⟩ :=
        (IsLocallyConstant.iff_exists_open _).1 (sf (idx y)).2.2 ⟨y.1, hidx y⟩
      obtain ⟨t, ht, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hA
      refine ⟨{z | z.1 ∈ t ∧ π z.1 ∈ U (idx y)},
        (ht.inter hopen).preimage continuous_subtype_val, ⟨hyA, hidx y⟩, fun z hz => ?_⟩
      rw [hs z (idx y) hz.2]
      exact hAc ⟨z.1, hz.2⟩ hz.1
  refine ⟨⟨s, hmem⟩, fun i => Subtype.ext (funext fun z => hs ⟨z.1, le_iSup U i z.2⟩ i z.2),
    fun s' hs' => Subtype.ext (funext fun y => ?_)⟩
  exact congrArg (fun t : G.adelicLocalSystemSectionsOn Kinf V K (U (idx y)) =>
    t.1 ⟨y.1, hidx y⟩) (hs' (idx y))

/-- `adelicLocalSystemSections` is the group of global sections of the sheaf `𝒱` of `𝒱_K` on
`Sh_K` (for every `K`), so the degree-`0` `heckeOperator` acts on `H^0(Sh_K, 𝒱)`.
Catalogue: nt-con-the-adelic-local-system-k. -/
theorem adelicLocalSystemSections_addEquiv :
    Nonempty (G.adelicLocalSystemSections Kinf V K ≃+
      (G.adelicLocalSystemSheaf Kinf V K).presheaf.obj (op ⊤)) := by
  have htop : ∀ y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ),
      (DoubleCoset.mk G.diagonal.range ((G.splitComponent ⊔ Kinf).prod K) y :
        G.ShimuraManifold Kinf K) ∈ (⊤ : Opens (TopCat.of (G.ShimuraManifold Kinf K))) :=
    fun y => Opens.mem_top (α := G.ShimuraManifold Kinf K) _
  let e : G.adelicLocalSystemSections Kinf V K ≃+ G.adelicLocalSystemSectionsOn Kinf V K ⊤ :=
    { toFun := fun f => ⟨f.1 ∘ Subtype.val, fun y y' δ l hl he => by
          show f.1 y'.1 = δ • f.1 y.1
          rw [he]; exact f.2.1 y.1 δ l hl,
        f.2.2.comp_continuous continuous_subtype_val⟩
      invFun := fun f => ⟨fun y => f.1 ⟨y, htop y⟩, fun y δ l hl =>
          f.2.1 ⟨y, htop y⟩ ⟨_, htop _⟩ δ l hl rfl,
        f.2.2.comp_continuous (continuous_id.subtype_mk _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have := isIso_toSheafify (Opens.grothendieckTopology _)
    (adelicLocalSystemPresheaf_isSheaf G Kinf (V := V) (K := K))
  exact ⟨e.trans ((asIso (toSheafify (Opens.grothendieckTopology _)
    (G.adelicLocalSystemPresheaf Kinf V K))).app (op ⊤)).addCommGroupIsoToAddEquiv⟩

/-- Over the empty open of `Sh_K` there is exactly one section of `𝒱_K` (the empty function).
Catalogue: nt-con-the-adelic-local-system-k. -/
theorem adelicLocalSystemSectionsOn_bot_subsingleton :
    Subsingleton (G.adelicLocalSystemSectionsOn Kinf V K ⊥) :=
  ⟨fun _ _ => Subtype.ext (funext fun y =>
    ((Opens.mem_bot (α := G.ShimuraManifold Kinf K)).1 y.2).elim)⟩

/-- `H^0(Sh_K, 𝒱) ≃+ adelicLocalSystemSections`: the domain of the degree-`0` Hecke operator.
Catalogue: nt-con-hecke-operator-5. -/
theorem adelicLocalSystemCohomology_zero [HasExt.{w} (Sheaf (Opens.grothendieckTopology
      (TopCat.of (G.ShimuraManifold Kinf K))) AddCommGrpCat.{0})] :
    Nonempty (G.adelicLocalSystemCohomology Kinf V K 0 ≃+
      G.adelicLocalSystemSections Kinf V K) := by
  obtain ⟨e⟩ := adelicLocalSystemSections_addEquiv G Kinf (V := V) (K := K)
  exact ⟨(Sheaf.H.equiv₀ _ Limits.isTerminalTop).trans e.symm⟩

/-- `heckeIndex g K` is `K ∩ g⁻¹Kg`: `k ∈ heckeIndex g K` iff `gkg⁻¹ ∈ K`.
Catalogue: nt-con-hecke-operator-5. -/
theorem mem_heckeIndex (k : K) : k ∈ G.heckeIndex g K ↔ g * (k : G.points _) * g⁻¹ ∈ K := by
  simp only [heckeIndex, Subgroup.mem_subgroupOf, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply, inv_inv]

/-- A constant `v` is a global section of `𝒱_K` iff `v` is `G(ℚ)`-invariant.
Catalogue: nt-con-hecke-operator-5. -/
theorem const_mem_adelicLocalSystemSections_iff (v : V) :
    (fun _ => v) ∈ G.adelicLocalSystemSections Kinf V K ↔ ∀ δ : G.points ℚ, δ • v = v :=
  ⟨fun h δ => (h.1 1 δ 1 (one_mem _)).symm,
    fun h => ⟨fun _ δ _ _ => (h δ).symm, IsLocallyConstant.const v⟩⟩

/-- `T(g)` multiplies a constant `G(ℚ)`-fixed section by the degree `[K : K ∩ g⁻¹Kg]` (a sum over
all the cosets, not an average).
Catalogue: nt-con-hecke-operator-5. -/
theorem heckeOperator_const [Finite (K ⧸ G.heckeIndex g K)] (v : V)
    (hv : ∀ δ : G.points ℚ, δ • v = v) :
    (G.heckeOperator Kinf V g K ⟨_, (G.const_mem_adelicLocalSystemSections_iff Kinf v).2 hv⟩).1 =
      fun _ => Nat.card (K ⧸ G.heckeIndex g K) • v := by
  funext y
  dsimp only [heckeOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine (Finset.sum_eq_card_nsmul (b := v) fun q _ => ?_).trans ?_
  · induction q using Quotient.inductionOn'
    rfl
  · simp only [Finset.card_univ, Fintype.card_eq_nat_card]

/-- If `g⁻¹Kg = K` there is one coset and `(T(g)f)(y) = f(y(1, g⁻¹))`.
Catalogue: nt-con-hecke-operator-5. -/
theorem heckeOperator_apply_of_map_eq (hK : K.map (MulAut.conj g⁻¹).toMonoidHom = K)
    [Finite (K ⧸ G.heckeIndex g K)] (f : G.adelicLocalSystemSections Kinf V K)
    (y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ)) :
    (G.heckeOperator Kinf V g K f).1 y = f.1 (y.1, y.2 * g⁻¹) := by
  have : Subsingleton (K ⧸ G.heckeIndex g K) := ⟨fun c c' => by
    induction c using QuotientGroup.induction_on with | H k => ?_
    induction c' using QuotientGroup.induction_on with | H k' => ?_
    exact QuotientGroup.eq.2 (by rw [heckeIndex, Subgroup.mem_subgroupOf, hK]; exact (k⁻¹ * k').2)⟩
  let _ := Fintype.ofFinite (K ⧸ G.heckeIndex g K)
  refine (Fintype.sum_subsingleton _ ((1 : K) : K ⧸ G.heckeIndex g K)).trans ?_
  show f.1 (y.1, y.2 * (((1 : K) : G.points _) * g⁻¹)) = _
  rw [OneMemClass.coe_one, one_mul]

/-- `T(1)` is the identity on `H^0(Sh_K, 𝒱)`.
Catalogue: nt-con-hecke-operator-5. -/
theorem heckeOperator_one [Finite (K ⧸ G.heckeIndex 1 K)]
    (f : G.adelicLocalSystemSections Kinf V K) : G.heckeOperator Kinf V 1 K f = f :=
  Subtype.ext <| funext fun y => by
    rw [heckeOperator_apply_of_map_eq G Kinf 1 (by ext x; simp) f y, inv_one, mul_one]

end LinearAlgebraicGroup
