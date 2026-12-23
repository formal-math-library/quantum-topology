/-
The maps of moves over the integers carry elements of one parity to elements of one parity.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.StatementNotions.SignedContactElement.TwoGenerators
import Canon.Lemmas.StatementNotions.SignedStepMap.CarriedSigns
import Canon.StatementNotions.SignedStepMap
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallDeformation

/-!
# The parity of the maps of moves over the integers

The generators of a Heegaard pair have a parity, the sign of the intersection of the two tori there.
The differential over the integers changes it, so a hat class has an even and an odd part.  The
isomorphism of every move carries the two parts of a class to the two parts of its image.

## Main definitions

* `StatementNotions.StepParity.parity`: the parity of a generator.
* `StatementNotions.StepParity.KeepsParts`: maps that carry the parts to the parts.

## Main results

* `StatementNotions.StepParity.keepsParts_of_isSignedStepMap`: the isomorphism of every step does.
* `StatementNotions.StepParity.exists_equiv_isHomogeneousModulo_iff`: the classes of one parity of two
  generators without differential.
* `StatementNotions.StepParity.exists_equiv_not_isHomogeneousModulo`: some automorphisms do not.
-/

noncomputable section

namespace StatementNotions.StepParity

open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.MaslovParity FloerAnalysis
  FarFloer.ContactIndependence FurtherProofs.OpenBook TorusSigns FloerTheory.SignedRectangles
  FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff Polynomial

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {o : D.Orientations} {o' : D'.Orientations}
  {J : D.StructurePath} {J' : D'.StructurePath}

/-- The parity of a generator: zero where the two tori cross positively, otherwise one. -/
def parity (x : D.Generator) : ℤ := if torusSign D.lower D.upper x = 1 then 0 else 1

/-- The sign of a generator is that of its parity. -/
theorem negOnePow_parity (x : D.Generator) :
    (parity x).negOnePow = torusSign D.lower D.upper x := by
  unfold parity
  split_ifs with h
  · simp [h]
  · simp [(Int.units_eq_one_or _).resolve_left h]

/-- Numbers agree modulo two when their signs do. -/
theorem modEq_two_iff {m n : ℤ} : m ≡ n [ZMOD ((2 : ℕ) : ℤ)] ↔ m.negOnePow = n.negOnePow := by
  rw [Int.negOnePow_eq_iff, Int.modEq_iff_dvd, Nat.cast_ofNat, ← even_iff_two_dvd, ← neg_sub,
    even_neg]

/-- The coefficients of the differential over the integers. -/
abbrev diskCoefficient (o : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) (x y : G)
    (n : ℤ) : ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
    (fun φ O => CoherentOrientation.diskSign o (x := x.1) (y := y.1) J φ O) n

/-- The circles of a diagram are smoothly embedded and disjoint, and they cross. -/
theorem circles (D : AnalyticDiagram X.orientation) :
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.lower i)) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.upper i)) ∧
      IsCurveFamily D.lower ∧ IsCurveFamily D.upper ∧ Crosses D.lower D.upper :=
  ⟨fun i => PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure (fun _ => rfl)
      (D.isDiagram.lower_isSmoothEmbedding i),
    fun i => PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure (fun _ => rfl)
      (D.isDiagram.upper_isSmoothEmbedding i),
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩⟩

/-- A class of discs of index `μ` between two generators changes the parity by `μ`. -/
theorem negOnePow_eq {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {μ : ℤ} (h : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    μ.negOnePow = torusSign D.lower D.upper x * torusSign D.lower D.upper y :=
  let ⟨_, _, ha, hb, hab⟩ := circles D
  negOnePow_eq_torusSign ha hb hab h x.2 y.2

/-- **The differential over the integers changes the parity.** -/
theorem lowersByOne (o : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) :
    LowersByOne (fun x : G => parity x.1) 2 (diskCoefficient o J G) := by
  intro x y n hne
  unfold diskCoefficient AnalyticDiagram.integralHomology.count at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  split_ifs at hφ with h
  · have h1 := negOnePow_eq ((h.1 1).2 rfl)
    rw [modEq_two_iff, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one,
      negOnePow_parity, negOnePow_parity, Int.negOnePow_neg, h1, ← mul_assoc, Int.units_mul_self,
      one_mul]
  · exact absurd rfl hφ

/-- The map of hat groups carries the even and the odd part of a class to the parts of its image. -/
def KeepsParts {G : Set D.Generator} {G' : Set D'.Generator}
    (m : D.integralHomology o J .hat G →ₗ[ℤ[X]] D'.integralHomology o' J' .hat G') : Prop :=
  ShiftsParts (lowersByOne o J G) (lowersByOne o' J' G') m

/-- **Maps induced by coefficients that change all signs alike.** -/
theorem keepsParts_of_levelMap {G : Set D.Generator} {G' : Set D'.Generator}
    {m : D.integralHomology o J .hat G →ₗ[ℤ[X]] D'.integralHomology o' J' .hat G'}
    {c : G → G' → ℤ → ℤ} (hm : InducesOnHomology (levelMap c Flavour.hat.levels) m)
    (h : ∃ C : ℤˣ, ∀ x y n, c x y n ≠ 0 →
      torusSign D'.lower D'.upper y.1 = C * torusSign D.lower D.upper x.1) : KeepsParts m := by
  obtain ⟨C, hC⟩ := h
  refine ShiftsParts.of_inducesOnHomology (s := if C = 1 then 0 else 1) hm fun x y n hne => ?_
  rw [modEq_two_iff, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one,
    negOnePow_parity, negOnePow_parity, hC x y n hne, mul_comm]
  congr 1
  split_ifs with h
  · simp [h]
  · simp [(Int.units_eq_one_or _).resolve_left h]

section Moves

variable {m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
    D'.integralHomology o' J' .hat (D'.spinGenerators s)}

/-- An image diagram has the images of the circles. -/
theorem range_eq_of_isImageDiagram {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    {h : D.Surface ≃ₜ D'.Surface} (hI : IsImageDiagram d D D' h) :
    (range fun i => range (h ∘ D.lower i)) = range (range ∘ D'.lower) ∧
      (range fun i => range (h ∘ D.upper i)) = range (range ∘ D'.upper) := by
  obtain ⟨-, -, -, hh, hl, hu, -⟩ := hI
  have hinj := D'.isDiagram.complexStructure.isEmbedding.injective.image_injective.image_injective
  have key : ∀ {n n' : ℕ} (c : Fin n → Circle → D.Surface) (c' : Fin n' → Circle → D'.Surface),
      (range fun i => d '' range (D.inclusion ∘ c i)) =
        (range fun i => range (D'.inclusion ∘ c' i)) →
      (range fun i => range (h ∘ c i)) = range (range ∘ c') := fun c c' hc => by
    refine hinj ?_
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans
      (hc.trans (congrArg range (funext fun i => range_comp D'.inclusion (c' i))))
    show D'.inclusion '' range (h ∘ c i) = _
    rw [← range_comp, ← range_comp, ← comp_assoc, hh, comp_assoc]
  exact ⟨key _ _ hl, key _ _ hu⟩

/-- A non-zero coefficient of a signed relation matches its generators. -/
theorem of_signedPointCoefficient_ne_zero {G G' : Type*} {r : G → G' → Prop} {ε : G → G' → ℤˣ}
    {x : G} {y : G'} {n : ℤ} (h : signedPointCoefficient r ε x y n ≠ 0) : r x y := by
  unfold signedPointCoefficient at h
  split_ifs at h with h0
  · exact h0.2
  · exact absurd rfl h

/-- Maps given by the matching of generators of an image diagram. -/
theorem keepsParts_of_carries {h : D.Surface ≃ₜ D'.Surface}
    {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hI : IsImageDiagram d D D' h)
    (hk : KeepsCrossings h D.lower D.upper) {ε : D.Generator → D'.Generator → ℤˣ}
    (hm : IsInducedBySignedRelation (Carries h) ε o o' .hat J J' (D.spinGenerators s)
      (D'.spinGenerators s) m) : KeepsParts m := by
  obtain ⟨-, -, ha, hb, -⟩ := circles D
  obtain ⟨-, -, ha', hb', -⟩ := circles D'
  obtain ⟨C, hC⟩ := exists_torusSign_of_carries ha hb ha' hb' hk
    (range_eq_of_isImageDiagram hI).1 (range_eq_of_isImageDiagram hI).2
  exact keepsParts_of_levelMap hm
    ⟨C, fun x y n hne => hC _ x.1.2 _ (of_signedPointCoefficient_ne_zero hne :)⟩

/-- **The map of a diffeomorphism.** -/
theorem keepsParts_of_isTransport {h : D.Surface ≃ₜ D'.Surface}
    {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hT : IsTransport d D J D' J' h)
    {ε : D.Generator → D'.Generator → ℤˣ}
    (hm : IsInducedBySignedRelation (Carries h) ε o o' .hat J J' (D.spinGenerators s)
      (D'.spinGenerators s) m) : KeepsParts m := by
  obtain ⟨hal, hau, ha, hb, hab⟩ := circles D
  exact keepsParts_of_carries hT.1 (.of_piece (e := h.toOpenPartialHomeomorph)
    hT.2.1.mdifferentiableOn hal hau ha.disjoint hb.disjoint hab (fun _ _ => trivial)
    fun _ _ => trivial) hm

/-- Two generators joined by strips of index zero have one parity. -/
theorem torusSign_eq_of_signedStripCount_ne_zero
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}
    {x y : D.spinGenerators s} {n : ℤ}
    (hne : signedStripCount D.basepoint o J K T x.1 y.1 n ≠ 0) :
    torusSign D.lower D.upper y.1.1 = torusSign D.lower D.upper x.1.1 := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  split_ifs at hφ with h0
  · have h1 := negOnePow_eq ((h0.1 0).2 rfl)
    rw [Int.negOnePow_zero] at h1
    rw [← one_mul (torusSign D.lower D.upper y.1.1), h1, mul_assoc, Int.units_mul_self, mul_one]
  · exact absurd rfl hφ

/-- **The map of a change of path**, with signs at the generators. -/
theorem keepsParts_of_isSignedContinuation {o' : D.Orientations} {J' : D.StructurePath}
    {m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o' J' .hat (D.spinGenerators s)}
    (hm : IsSignedContinuation o o' .hat s J J' m) : KeepsParts m := by
  obtain ⟨T, K, ε, -, -, -, hm⟩ := hm
  exact keepsParts_of_levelMap hm ⟨1, fun x y n hne =>
    (torusSign_eq_of_signedStripCount_ne_zero (right_ne_zero_of_mul hne)).trans (one_mul _).symm⟩

/-- **The signed count of strips.** -/
theorem keepsParts_of_isSignedStripCount {J' : D.StructurePath}
    {m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' .hat (D.spinGenerators s)}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hm : IsSignedStripCount o J J' m U) : KeepsParts m := by
  obtain ⟨T, K, -, -, hm⟩ := hm
  exact keepsParts_of_levelMap (c := fun x y : D.spinGenerators s =>
    signedStripCount D.basepoint o J K T x.1 y.1) hm ⟨1, fun x y n hne =>
      (torusSign_eq_of_signedStripCount_ne_zero hne).trans (one_mul _).symm⟩

/-- **The map of a change of the complex structure and the path.** -/
theorem keepsParts_of_isSignedPerturbation {n n' : FloerVertex X .hat s}
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (he : IsSignedPerturbation o o' e) :
    KeepsParts e.toLinearMap := by
  induction he with
  | count _ e he => exact keepsParts_of_isSignedStripCount he
  | unchanged small _ e he =>
    have hh := small.isImageDiagram (right_mem_Icc.2 zero_le_one)
    exact keepsParts_of_carries hh (.of_inclusion hh.1 (by simpa using hh.2.1.symm)
      (by simpa using hh.2.2.1.symm) (hh.2.2.2.1.trans rfl)) he
  | trans e e' _ _ ih ih' => exact ih'.comp ih

/-- **The signs of generators with the crossing of a stabilisation added** are the old ones times
one sign. -/
theorem exists_torusSign_of_appendsCrossing {K : StabilisationDatum D J} {η : Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum η ≃ₜ D'.Surface} (hg : D'.genus = D.genus + 1)
    (hpl : K.IsPlacedBy η D' J' h) :
    ∃ C : ℤˣ, ∀ (x : D.Generator) (y : D'.Generator), K.AppendsCrossing η h x.1 y.1 →
      torusSign D'.lower D'.upper y = C * torusSign D.lower D.upper x := by
  obtain ⟨hal, hau, ha, hb, hab⟩ := circles D
  obtain ⟨-, -, ha', hb', -⟩ := circles D'
  obtain ⟨hh, -, -, hl, hu, -⟩ := hpl
  have hP := K.isPlumbing η
  let e₁ := (K.oldPart η).trans h.toOpenPartialHomeomorph
  let e₂ := (K.newPart η).trans h.toOpenPartialHomeomorph
  have he₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source :=
    hh.comp_mdifferentiableOn (hP.2.2.1.mono inter_subset_left)
  have he₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source :=
    hh.comp_mdifferentiableOn (hP.2.2.2.1.mono inter_subset_left)
  have hk : KeepsCrossings e₁ D.lower D.upper :=
    .of_piece he₁ hal hau ha.disjoint hb.disjoint hab
      (fun i s => ⟨mem_oldPart_source (.inl (mem_iUnion.2 ⟨i, s, rfl⟩)), trivial⟩)
      fun i s => ⟨mem_oldPart_source (.inr (mem_iUnion.2 ⟨i, s, rfl⟩)), trivial⟩
  have hk' : KeepsCrossings e₂ (fun _ : Fin 1 => K.lowerCircle) fun _ => K.upperCircle :=
    .of_piece he₂ (fun _ => K.isSmoothEmbedding_lowerCircle)
      (fun _ => K.isSmoothEmbedding_upperCircle) (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ _ s t h => (K.positive s t h).ne')
      (fun _ s => ⟨mem_newPart_source (.inl ⟨s, rfl⟩), trivial⟩)
      fun _ s => ⟨mem_newPart_source (.inr ⟨s, rfl⟩), trivial⟩
  have hne : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i),
      ∀ t ∈ range K.lowerCircle ∪ range K.upperCircle, e₁ x ≠ e₂ t :=
    fun x hx t ht => h.injective.ne (oldPart_ne_newPart hx ht)
  have hL : ∀ i s, D.lower i s ∈ (⋃ i, range (D.lower i)) ∪
      ⋃ i, range (D.upper i) := fun i s => .inl (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hU : ∀ i s, D.upper i s ∈ (⋃ i, range (D.lower i)) ∪
      ⋃ i, range (D.upper i) := fun i s => .inr (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨⟨u, hu₁⟩, w, hw₁⟩ := crossing_mem (K := K)
  obtain ⟨C, hC⟩ := exists_torusSign_of_cons ha hb ha' hb' hk (c := e₂ ∘ K.lowerCircle)
    (c' := e₂ ∘ K.upperCircle) (by omega)
    (isCurveFamily_cons hk'.left hk.left fun i s t => (hne _ (hL i t) _ (.inl ⟨s, rfl⟩)).symm)
    (isCurveFamily_cons hk'.right hk.right fun i s t => (hne _ (hU i t) _ (.inr ⟨s, rfl⟩)).symm)
    (fun i j => Fin.cases (Fin.cases (hk'.crosses 0 0)
        (fun j s t he => absurd he (hne _ (hU j t) _ (.inl ⟨s, rfl⟩)).symm) j)
      (fun i => Fin.cases (fun s t he => absurd he (hne _ (hL i s) _ (.inr ⟨t, rfl⟩)))
        (fun j => hk.crosses i j) j) i)
    (congrArg e₂ (hu₁.trans hw₁.symm)) (by rw [hl]; simp only [range_comp]; rfl)
    (by rw [hu]; simp only [range_comp]; rfl)
  refine ⟨C, fun x y hxy => ?_⟩
  obtain ⟨p, τ, hp, hy⟩ := hxy
  rw [← hy, ← hp, ← hC p (hp ▸ x.2) τ]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  cases hi : τ i <;> simp [joinTuple, hi, ← hu₁, e₁, e₂]

/-- **The map of a stabilisation.** -/
theorem keepsParts_of_isSignedStabilisationMap {K : StabilisationDatum D J} {η : ℝ}
    (hm : IsSignedStabilisationMap K η J' o o' m) : KeepsParts m := by
  obtain ⟨hg, hη, h, hpl, -, hσ⟩ := hm
  obtain ⟨C, hC⟩ := exists_torusSign_of_appendsCrossing hg hpl
  exact keepsParts_of_levelMap hσ
    ⟨C, fun x y k hne => hC x.1 y.1 (of_signedPointCoefficient_ne_zero hne :)⟩

end Moves

section Triangles

/-- A non-zero signed count of triangles comes from a class of index zero. -/
theorem exists_class_of_levelCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {z : S}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)} {n : ℤ}
    (h : τ.levelCount z K x y v n ≠ 0) :
    ∃ ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v,
      IsTriangleIndex a b c ψ 0 := by
  obtain ⟨ψ, hψ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  split_ifs at hψ with h0
  · exact ⟨ψ, (h0.1 0).2 rfl⟩
  · exact absurd rfl hψ

/-- A non-zero term of a sum over the corners of a chain. -/
theorem exists_mem_support_of_sum_ne_zero {Q : Type*} {θ : Q →₀ ℤ} {F : Q → ℤ}
    (h : (θ.sum fun q k => k * F q) ≠ 0) : ∃ q ∈ θ.support, F q ≠ 0 :=
  let ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  ⟨q, hq, right_ne_zero_of_mul hne⟩

/-- **Torsion generators of one degree have equal signs.** -/
theorem exists_torusSign_eq_of_isTorsionDegree {R S : Type*} [Zero R] [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {z : S}
    (hone : ∀ y y', IsTorsionGenerator (range ∘ a) (range ∘ b) z y →
      IsTorsionGenerator (range ∘ a) (range ∘ b) z y' →
        AreInOneSpinClass (range ∘ a) (range ∘ b) z y y')
    {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
    (hM : IsTorsionDegree (range ∘ a) (range ∘ b) z M) {e : ℤ}
    {θ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) × ↥(Iic (0 : ℤ)) →₀ R}
    (hθ : ∀ q ∈ θ.support, IsTorsionGenerator (range ∘ a) (range ∘ b) z q.1 ∧
      M q.1 + 2 * (q.2 : ℤ) = e) :
    ∃ C : ℤˣ, ∀ q ∈ θ.support, torusSign a b q.1 = C := by
  rcases θ.support.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · exact ⟨1, by simp [h]⟩
  refine ⟨torusSign a b q.1, fun q' hq' => ?_⟩
  obtain ⟨φ, μ, n, hμ, hn⟩ := hone q.1 q'.1 (hθ q hq).1 (hθ q' hq').1
  have h1 := hM q.1 q'.1 (hθ q hq).1 (hθ q' hq').1 φ μ n hμ hn
  have h2 := (hθ q hq).2
  have h3 := (hθ q' hq').2
  have h4 := negOnePow_eq_torusSign ha hb hab hμ q.1.2 q'.1.2
  rw [show μ = 2 * ((q'.2 : ℤ) - q.2 + n) by omega, Int.negOnePow_two_mul] at h4
  rw [← one_mul (torusSign a b q'.1), ← Int.units_mul_self (torusSign a b q.1), mul_assoc, ← h4,
    mul_one]

/-- **The terms of a top generator have equal signs.** -/
theorem torusSign_eq_of_isIntegralTopGenerator {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {z : S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus (range ∘ a)) (torus (range ∘ b))}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {θ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator _ _ z B o J θ) :
    ∃ C : ℤˣ, ∀ q ∈ θ.support, torusSign a b q.1 = C :=
  let ⟨_, hone, _, _, hM, hθM, _⟩ := hθ
  exists_torusSign_eq_of_isTorsionDegree ha hb hab hone hM hθM

variable {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}

/-- **The map of a change of the upper circles.** -/
theorem keepsParts_of_isSignedUpperMap
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (hm : IsSignedUpperMap σ o o' m) : KeepsParts m := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, F, hθ, -, -, -, -, hm⟩ := hm
  obtain ⟨hal, hau, ha, hb, hab⟩ := circles n.diagram
  obtain ⟨-, -, ha', hb', -⟩ := circles n'.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  obtain ⟨C₁, h₁⟩ := torusSign_eq_of_isIntegralTopGenerator hb hc σ.transverse_upper hθ
  obtain ⟨C₂, h₂⟩ := exists_torusSign_of_carries ha hc ha' hb'
    (.of_piece (e := σ.surfaceEquiv.toOpenPartialHomeomorph) σ.holomorphic.1.mdifferentiableOn hal
      σ.third_isSmoothEmbedding ha.disjoint hc.disjoint σ.transverse_lower (fun _ _ => trivial)
      fun _ _ => trivial) σ.lower_eq σ.upper_eq
  refine keepsParts_of_levelMap
    (c := fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
      middleCoefficient τ n.diagram.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1) hm
    ⟨C₂ * C₁, fun x y k hne => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  split_ifs at hv with hcv
  · obtain ⟨q, hq, hqn⟩ := exists_mem_support_of_sum_ne_zero (right_ne_zero_of_mul hv)
    obtain ⟨ψ, hψ⟩ := exists_class_of_levelCount τ hqn
    have h3 := negOnePow_eq_torusSign_triangle ha hb hc hab σ.transverse_upper σ.transverse_lower hψ
    rw [Int.negOnePow_zero, h₁ q hq] at h3
    rw [h₂ _ v.2 _ hcv, mul_assoc, mul_comm C₁, ← one_mul (torusSign _ _ v.1), h3, mul_assoc,
      Int.units_mul_self, mul_one]
  · exact absurd rfl hv

/-- **The map of a change of the lower circles.** -/
theorem keepsParts_of_isSignedLowerMap
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (hm : IsSignedLowerMap σ o o' m) : KeepsParts m := by
  obtain ⟨J₂, oα, oγ, θ, τ, K, F, hθ, -, -, -, -, hm⟩ := hm
  obtain ⟨hal, hau, ha, hb, hab⟩ := circles n.diagram
  obtain ⟨-, -, ha', hb', -⟩ := circles n'.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  have hca : Crosses σ.third n.diagram.lower := Duality.crosses_symm σ.transverse_lower
  have hcb : Crosses σ.third n.diagram.upper := Duality.crosses_symm σ.transverse_upper
  obtain ⟨C₁, h₁⟩ := torusSign_eq_of_isIntegralTopGenerator hc ha hca hθ
  obtain ⟨C₂, h₂⟩ := exists_torusSign_of_carries hc hb ha' hb'
    (.of_piece (e := σ.surfaceEquiv.toOpenPartialHomeomorph) σ.holomorphic.1.mdifferentiableOn
      σ.third_isSmoothEmbedding hau hc.disjoint hb.disjoint hcb (fun _ _ => trivial)
      fun _ _ => trivial) σ.lower_eq σ.upper_eq
  refine keepsParts_of_levelMap
    (c := fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
      firstCoefficient τ n.diagram.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1) hm
    ⟨C₂ * C₁, fun x y k hne => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  split_ifs at hv with hcv
  · obtain ⟨q, hq, hqn⟩ := exists_mem_support_of_sum_ne_zero (right_ne_zero_of_mul hv)
    obtain ⟨ψ, hψ⟩ := exists_class_of_levelCount τ hqn
    have h3 := negOnePow_eq_torusSign_triangle hc ha hb hca hab hcb hψ
    rw [Int.negOnePow_zero, h₁ q hq] at h3
    rw [h₂ _ v.2 _ hcv, mul_assoc, ← one_mul (torusSign _ _ v.1), h3, mul_assoc,
      Int.units_mul_self, mul_one]
  · exact absurd rfl hv

end Triangles

/-- **The isomorphism of every step** carries the even and the odd part of a class to the two parts
of its image. -/
theorem keepsParts_of_isSignedStepMap {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsSignedStepMap n n' o o' e) : KeepsParts e.toLinearMap := by
  induction h with
  | signs ε hε e he =>
    exact keepsParts_of_levelMap he
      ⟨1, fun x y n hne => by rw [one_mul, (of_signedPointCoefficient_ne_zero hne :)]⟩
  | diffeomorphism d hd h hh F hF ho e he => exact keepsParts_of_isTransport hh he
  | perturbation e he => exact keepsParts_of_isSignedPerturbation he
  | upper σ e he => exact keepsParts_of_isSignedUpperMap he
  | lower σ e he => exact keepsParts_of_isSignedLowerMap he
  | stabilisation K hs hK ε J' _ long m hm c hc e he =>
    exact he ▸
      (keepsParts_of_isSignedStripCount hc).comp (keepsParts_of_isSignedStabilisationMap hm)
  | symm e _ ih => exact ih.symm

/-- **Two generators of different degrees** without differential have the group `ℤ²`.  The
homogeneous classes are those on the axes. -/
theorem exists_equiv_isHomogeneousModulo_iff {G : Type*} {M : G → ℤ} {N : ℕ} {c : G → G → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) {x y : G} (hG : ∀ z, z = x ∨ z = y)
    (hxy : ¬ M x ≡ M y [ZMOD (N : ℤ)]) :
    ∃ e : levelHomology c Flavour.hat.levels ≃+ ℤ × ℤ,
      (∀ h, IsGeneratorClass x h ↔ e h = (1, 0)) ∧ (∀ h, IsGeneratorClass y h ↔ e h = (0, 1)) ∧
      ∀ h, IsHomogeneousModulo M N h ↔ (e h).1 = 0 ∨ (e h).2 = 0 :=
  let ⟨e, he, h1, h2⟩ := exists_equiv_prod hc (fun h => hxy (by rw [h])) hG
  ⟨e, h1, h2, isHomogeneousModulo_iff_of_hatClass hG hxy he⟩

/-- **Some automorphism mixes the parts**: where the differential vanishes and two generators have
different degrees, an automorphism carries a homogeneous class to one that is not. -/
theorem exists_equiv_not_isHomogeneousModulo {G : Type*} {M : G → ℤ} {N : ℕ} {c : G → G → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) {x y : G} (hxy : ¬ M x ≡ M y [ZMOD (N : ℤ)]) :
    ∃ (e : levelHomology c Flavour.hat.levels)
      (F : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c Flavour.hat.levels),
      IsHomogeneousModulo M N e ∧ ¬ IsHomogeneousModulo M N (F e) := by
  classical
  have hd := levelDifferential_eq_zero hc
  have hne : x ≠ y := fun h => hxy (h ▸ rfl)
  let l : Flavour.hat.levels := ⟨0, rfl⟩
  let t : (G × Flavour.hat.levels →₀ ℤ) →ₗ[ℤ] (G × Flavour.hat.levels →₀ ℤ) :=
    Finsupp.lsingle (y, l) ∘ₗ Finsupp.lapply (x, l)
  have ht : ∀ v, t (t v) = 0 := fun v => by simp [t, hne.symm]
  obtain ⟨m, hm⟩ := exists_hatHomology_map (c := c) (c' := c) (LinearMap.id + t)
    (fun _ _ => hd _) fun u => by rw [hd, map_zero]; exact zero_mem _
  obtain ⟨m', hm'⟩ := exists_hatHomology_map (c := c) (c' := c) (LinearMap.id - t)
    (fun _ _ => hd _) fun u => by rw [hd, map_zero]; exact zero_mem _
  refine ⟨hatClass c (.single (x, l) 1) (hd _), .ofLinearMap m m' ?_ ?_, ?_, ?_⟩
  · refine LinearMap.ext fun e => ?_
    obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
    rw [LinearMap.comp_apply, hm', hm]
    exact hatClass_congr (hw := hv) (by simp [ht])
  · refine LinearMap.ext fun e => ?_
    obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
    rw [LinearMap.comp_apply, hm, hm']
    exact hatClass_congr (hw := hv) (by simp [ht])
  · exact ⟨M x, .single (x, l) 1, _, fun p hp => by
      rw [(Finsupp.mem_support_single _ _ _).1 hp |>.1]; simp [levelDegree, l], rfl⟩
  · rintro ⟨k, v, hv, hk, h⟩
    have hvw : v = .single (x, l) 1 + .single (y, l) 1 :=
      hatClass_inj hc (hv := hd _) (hw := hd _)
        (h.trans ((hm _ _).trans (hatClass_congr (by simp [t]))))
    have h1 := hk (x, l) (by simp [hvw, hne])
    have h2 := hk (y, l) (by simp [hvw, hne.symm])
    exact hxy (by simpa [levelDegree, l] using h1.trans h2.symm)

end StatementNotions.StepParity

end
