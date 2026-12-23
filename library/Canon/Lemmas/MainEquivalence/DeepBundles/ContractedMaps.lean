import Canon.Lemmas.MainEquivalence.DeepBundles.SplitFamilies
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalFamily
import Canon.Lemmas.SatakeTheory.Parabolic.Contraction

/-!
# Contraction of maps of bundles

Let `M` be the fixed points of a cocharacter and `P` its attractor. Two maps of a torsor under `P`
to torsors under `M` differ by an isomorphism of these and a twisted point. The contraction of `P`
onto `M` joins the twisted point with the unit.

## Main results

* `LanglandsSpectral.exists_hom_act_eq`: two maps differ by an isomorphism and a twisted point.
* `MainEquivalence.exists_contractedFamily`: the contraction.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG HopfAlgebra LanglandsSpectral PositiveGradedBialgebra
  SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}

/-- Maps of torsors over a map of bases are moved by twisted points. -/
theorem HomAlong.exists_toAlgHom_eq_act {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] {ψ : A →ₐ[k] A'} {E : AffineTorsor k H A} {V : AffineTorsor k L A'}
    (σ : HomAlong i ψ E V) (g : twistedPoints i r V) :
    ∃ κ : HomAlong i ψ E V, κ.toAlgHom = E.act σ.toAlgHom g := by
  let _ : Algebra A A' := ψ.toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let ε := E.baseChangeHom ψ
  obtain ⟨τ, hτ, -⟩ := existsUnique_extend ε (χ := AlgHom.id k A') (χ' := ψ) (fun _ ↦ rfl) σ
  refine ⟨(τ.move g).compHom ε fun _ ↦ rfl, ?_⟩
  rw [← hτ]
  exact E.isAlgebraCoaction.act_comp_of_isEquivariant _ ε.isEquivariant _ _

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- Two maps of a family to families for the smaller group differ by an isomorphism of these and a
twisted point. -/
theorem exists_hom_act_eq (hir : ∀ x, i (r x) = x) {E : TwoChartTorsor H C R}
    {W W' : TwoChartTorsor L C R} (q : FamilyAlong i E W) (q' : FamilyAlong i E W') :
    ∃ (b : TwoChartTorsor.Hom (AlgHom.id k R) W W') (u₀ : twistedPoints i r W'.P₀)
      (u₁ : twistedPoints i r W'.P₁), mapTwisted W'.ι₀ u₀ = mapTwisted W'.ι₁ u₁ ∧
      E.P₀.act (b.map₀.comp q.hom₀.toAlgHom) u₀ = q'.hom₀.toAlgHom ∧
      E.P₁.act (b.map₁.comp q.hom₁.toAlgHom) u₁ = q'.hom₁.toAlgHom := by
  have h₀ : q'.hom₀.map E.ι₀ W'.ι₀ = q'.hom := HomAlong.map_eq q'.comm₀
  have h₁ : q'.hom₁.map E.ι₁ W'.ι₁ = q'.hom := HomAlong.map_eq q'.comm₁
  obtain ⟨h, e₀, e₁, e⟩ := exists_familyAlong_comp_eq_id hir (τ₀ := q'.hom₀) (τ₁ := q'.hom₁)
    (s := 1) (by rw [h₀, h₁]; exact HomAlong.ext (E.P.act_one _))
  rw [h₀] at e
  let m : TwoChartTorsor.Hom (AlgHom.id k R) W' W :=
    ⟨q.hom₀.toAlgHom.comp h.hom₀.toAlgHom, q.hom₁.toAlgHom.comp h.hom₁.toAlgHom,
      q.hom.toAlgHom.comp h.hom.toAlgHom, fun b ↦ by simp [HomAlong.map_algebraMap],
      fun b ↦ by simp [HomAlong.map_algebraMap], fun b ↦ by simp [HomAlong.map_algebraMap],
      HomAlong.isEquivariant_comp hir _ _, HomAlong.isEquivariant_comp hir _ _,
      HomAlong.isEquivariant_comp hir _ _,
      by rw [AlgHom.comp_assoc, h.comm₀, ← AlgHom.comp_assoc, q.comm₀, AlgHom.comp_assoc],
      by rw [AlgHom.comp_assoc, h.comm₁, ← AlgHom.comp_assoc, q.comm₁, AlgHom.comp_assoc]⟩
  obtain ⟨b, ⟨b₀, b₁, b'⟩, -⟩ := m.exists_inverse
  let σ₀ : HomAlong i (AlgHom.id k _) E.P₀ W'.P₀ := q.hom₀.homComp b.hom₀ fun _ ↦ by simp
  let σ₁ : HomAlong i (AlgHom.id k _) E.P₁ W'.P₁ := q.hom₁.homComp b.hom₁ fun _ ↦ by simp
  let σ : HomAlong i (AlgHom.id k _) E.P W'.P := q.hom.homComp b.homOverlap fun _ ↦ by simp
  obtain ⟨u₀, hu₀, -⟩ := h.hom₀.existsUnique_move_eq (σ := σ₀) b₀ e₀
  obtain ⟨u₁, hu₁, -⟩ := h.hom₁.existsUnique_move_eq (σ := σ₁) b₁ e₁
  have k₀ : σ₀.map E.ι₀ W'.ι₀ = σ := HomAlong.map_eq (by
    change (b.map.comp q.hom.toAlgHom).comp E.ι₀.toAlgHom =
      W'.ι₀.toAlgHom.comp (b.map₀.comp q.hom₀.toAlgHom)
    rw [AlgHom.comp_assoc, q.comm₀, ← AlgHom.comp_assoc, b.comm₀, AlgHom.comp_assoc])
  have k₁ : σ₁.map E.ι₁ W'.ι₁ = σ := HomAlong.map_eq (by
    change (b.map.comp q.hom.toAlgHom).comp E.ι₁.toAlgHom =
      W'.ι₁.toAlgHom.comp (b.map₁.comp q.hom₁.toAlgHom)
    rw [AlgHom.comp_assoc, q.comm₁, ← AlgHom.comp_assoc, b.comm₁, AlgHom.comp_assoc])
  exact ⟨b, u₀, u₁, (h.hom.existsUnique_move_eq (σ := σ) b' e).unique
    (by rw [← k₀, ← HomAlong.map_move, hu₀, h₀]) (by rw [← k₁, ← HomAlong.map_move, hu₁, h₁]),
    congrArg HomAlong.toAlgHom hu₀, congrArg HomAlong.toAlgHom hu₁⟩

end LanglandsSpectral

namespace MainEquivalence

variable {k H Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Y]
  (T : CharacterAction k H Y) (l : Y →+ ℤ)

section Contract

variable {R : Type u} [CommRing R] [Algebra k R] (hl : attractorIdeal T l ≤ fixedIdeal T l)

/-- The parameter `0` contracts a point to its image in the fixed subgroup. -/
theorem contract_zero_eq (g : Points k (H ⧸ attractorIdeal T l) R) : contract T l 0 g =
    Points.comap (inclusionHom (k := k) hl) (Points.comap (leviHom T l) g) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun b ↦ ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact (pointHom_leviAlgHom T l g a).symm

/-- The contraction does not change the image in the fixed subgroup. -/
theorem comap_leviHom_contract (s : R) (g : Points k (H ⧸ attractorIdeal T l) R) :
    Points.comap (leviHom T l) (contract T l s g) = Points.comap (leviHom T l) g := by
  refine Points.toAlgHom_injective (AlgHom.ext fun b ↦ ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine (pointHom_leviAlgHom T l (contract T l s g) a).trans ?_
  rw [contract_contract, zero_mul]
  exact (pointHom_leviAlgHom T l g a).symm

/-- The contraction keeps the points of closed subgroups of the fixed subgroup. -/
theorem contract_comap_inclusionHom {J : Ideal H} [J.IsHopfIdeal k] (hJ : fixedIdeal T l ≤ J)
    (h : attractorIdeal T l ≤ J) (s : R) (t : Points k (H ⧸ J) R) :
    contract T l s (Points.comap (inclusionHom (k := k) h) t) =
      Points.comap (inclusionHom (k := k) h) t := by
  refine attractorPoint_ext T l fun x hx a ha ↦ ?_
  rw [pointHom_contract_of_mem T l _ _ ha hx]
  obtain hx | hx := hx.eq_or_lt
  · rw [← hx, Int.toNat_zero, pow_zero, one_mul]
  · have h₀ : pointHom (Points.comap (inclusionHom (k := k) h) t) (Ideal.Quotient.mk _ a) = 0 :=
      subgroupPoints_vanish J t (hJ (Ideal.subset_span ⟨x, hx.ne', ha⟩))
    rw [h₀, mul_zero]

end Contract

variable {T l} {hl : attractorIdeal T l ≤ fixedIdeal T l} {A A' B B' : Type u} [CommRing A]
  [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The contraction of a twisted point by a function on the base is a twisted point. -/
theorem contract_mem_twistedPoints {V : AffineTorsor k (H ⧸ fixedIdeal T l) A} (s : A)
    {g : Points k (H ⧸ attractorIdeal T l) V.A}
    (hg : g ∈ twistedPoints (inclusionHom (k := k) hl) (leviHom T l) V) :
    contract T l (algebraMap A V.A s) g ∈
      twistedPoints (inclusionHom (k := k) hl) (leviHom T l) V := by
  refine ⟨(comap_leviHom_contract T l _ g).trans hg.1, fun B _ _ x t ↦ ?_⟩
  rw [pointsMap_contract, pointsMap_contract, V.act_algebraMap,
    ← contract_comap_inclusionHom T l le_rfl hl (x (algebraMap A V.A s)) t, ← contract_mul, hg.2,
    contract_mul]

/-- A map of torsors moved by the contraction of a twisted point. -/
theorem exists_toAlgHom_eq_contract {ψ : A →ₐ[k] A'} {E : AffineTorsor k (H ⧸ attractorIdeal T l) A}
    {V : AffineTorsor k (H ⧸ fixedIdeal T l) A} {V' : AffineTorsor k (H ⧸ fixedIdeal T l) A'}
    (σ : HomAlong (inclusionHom (k := k) hl) (AlgHom.id k A) E V) (c : AffineTorsor.Hom ψ V V')
    (s : A') (g : twistedPoints (inclusionHom (k := k) hl) (leviHom T l) V) :
    ∃ κ : HomAlong (inclusionHom (k := k) hl) ψ E V', κ.toAlgHom =
      E.act (c.toAlgHom.comp σ.toAlgHom)
        (contract T l (algebraMap A' V'.A s) (pointsMap k _ c.toAlgHom g)) :=
  (σ.homComp c fun _ ↦ rfl).exists_toAlgHom_eq_act
    ⟨_, contract_mem_twistedPoints s (mapTwisted c g).2⟩

/-- Maps moved by contracted points are compatible with restriction. -/
theorem act_contract_comp {ψ : A →ₐ[k] A'} {E : AffineTorsor k (H ⧸ attractorIdeal T l) A}
    {E' : AffineTorsor k (H ⧸ attractorIdeal T l) A'} (ι : AffineTorsor.Hom ψ E E')
    (φ : B →ₐ[k] B') {x : E.A →ₐ[k] B} {x' : E'.A →ₐ[k] B'} {s : B} {s' : B'}
    {g : Points k (H ⧸ attractorIdeal T l) B} {g' : Points k (H ⧸ attractorIdeal T l) B'}
    (hx : x'.comp ι.toAlgHom = φ.comp x) (hs : φ s = s') (hg : pointsMap k _ φ g = g') :
    (E'.act x' (contract T l s' g')).comp ι.toAlgHom = φ.comp (E.act x (contract T l s g)) := by
  rw [E.comp_act, pointsMap_contract, hs, hg, ← hx]
  exact E.isAlgebraCoaction.act_comp_of_isEquivariant _ ι.isEquivariant _ _

/-- A retraction of the base takes the contracted point back. -/
theorem comp_act_contract {E : AffineTorsor k (H ⧸ attractorIdeal T l) A} (x : E.A →ₐ[k] B)
    {c : B →ₐ[k] B'} {φ : B' →ₐ[k] B} (h : φ.comp c = AlgHom.id k B) (s : B')
    (g : Points k (H ⧸ attractorIdeal T l) B) :
    φ.comp (E.act (c.comp x) (contract T l s (pointsMap k _ c g))) =
      E.act x (contract T l (φ s) g) := by
  rw [E.comp_act, pointsMap_contract, pointsMap_pointsMap_apply, ← AlgHom.comp_assoc, h]
  rfl

variable [Algebra.FinitePresentation k H] {C : TwoChartCurve k}

/-- **Contraction of isomorphisms under an attractor.** Two maps of a family of torsors under the
attractor of `l` to families for the fixed points are joined by a family over the affine line. -/
theorem exists_contractedFamily {I : Ideal H} [I.IsHopfIdeal k] (hI : I = fixedIdeal T l)
    (hl : attractorIdeal T l ≤ I) {E : TwoChartTorsor (H ⧸ attractorIdeal T l) C A}
    {W W' : TwoChartTorsor (H ⧸ I) C A} (q : FamilyAlong (inclusionHom (k := k) hl) E W)
    (q' : FamilyAlong (inclusionHom (k := k) hl) E W') :
    ∃ (b : TwoChartTorsor.Hom (AlgHom.id k A) W W') (V : TwoChartTorsor (H ⧸ I) C (Polynomial A))
      (c : TwoChartTorsor.Hom Polynomial.CAlgHom W' V)
      (a₀ : TwoChartTorsor.Hom ((Polynomial.aeval (0 : A)).restrictScalars k) V W')
      (a₁ : TwoChartTorsor.Hom ((Polynomial.aeval (1 : A)).restrictScalars k) V W')
      (κ : FamilyHomAlong (inclusionHom (k := k) hl) Polynomial.CAlgHom E V),
      (a₀.map₀.comp c.map₀ = AlgHom.id k _ ∧ a₀.map₁.comp c.map₁ = AlgHom.id k _) ∧
      (a₁.map₀.comp c.map₀ = AlgHom.id k _ ∧ a₁.map₁.comp c.map₁ = AlgHom.id k _) ∧
      (a₀.map₀.comp κ.hom₀.toAlgHom = b.map₀.comp q.hom₀.toAlgHom ∧
        a₀.map₁.comp κ.hom₁.toAlgHom = b.map₁.comp q.hom₁.toAlgHom) ∧
      a₁.map₀.comp κ.hom₀.toAlgHom = q'.hom₀.toAlgHom ∧
        a₁.map₁.comp κ.hom₁.toAlgHom = q'.hom₁.toAlgHom := by
  subst hI
  have (J : Ideal H) : Algebra.FinitePresentation k (H ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨b, u₀, u₁, hu, h₀, h₁⟩ := exists_hom_act_eq (inclusionHom_leviHom T l) q q'
  obtain ⟨V, ⟨c⟩⟩ := W'.exists_hom (Polynomial.CAlgHom (R := k) (A := A))
  obtain ⟨κ₀, e₀⟩ := exists_toAlgHom_eq_contract (q.hom₀.homComp b.hom₀ fun _ ↦ by simp) c.hom₀
    (Polynomial.X ⊗ₜ 1) u₀
  obtain ⟨κ₁, e₁⟩ := exists_toAlgHom_eq_contract (q.hom₁.homComp b.hom₁ fun _ ↦ by simp) c.hom₁
    (Polynomial.X ⊗ₜ 1) u₁
  obtain ⟨κ, e⟩ := exists_toAlgHom_eq_contract (q.hom.homComp b.homOverlap fun _ ↦ by simp)
    c.homOverlap (Polynomial.X ⊗ₜ 1) (mapTwisted W'.ι₀ u₀)
  have comm₀ : κ.toAlgHom.comp E.ι₀.toAlgHom = V.ι₀.toAlgHom.comp κ₀.toAlgHom := by
    rw [e, e₀]
    refine act_contract_comp E.ι₀ V.ι₀.toAlgHom ?_ ?_ ?_
    · change (c.map.comp (b.map.comp q.hom.toAlgHom)).comp E.ι₀.toAlgHom =
        V.ι₀.toAlgHom.comp (c.map₀.comp (b.map₀.comp q.hom₀.toAlgHom))
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, q.comm₀, ← AlgHom.comp_assoc b.map, b.comm₀,
        AlgHom.comp_assoc, ← AlgHom.comp_assoc c.map, c.comm₀, AlgHom.comp_assoc]
    · rw [V.ι₀.map_algebraMap]
      simp
    · rw [coe_mapTwisted, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply]
      exact congrArg (fun f ↦ pointsMap k _ f _) c.comm₀.symm
  have comm₁ : κ.toAlgHom.comp E.ι₁.toAlgHom = V.ι₁.toAlgHom.comp κ₁.toAlgHom := by
    rw [e, e₁, hu]
    refine act_contract_comp E.ι₁ V.ι₁.toAlgHom ?_ ?_ ?_
    · change (c.map.comp (b.map.comp q.hom.toAlgHom)).comp E.ι₁.toAlgHom =
        V.ι₁.toAlgHom.comp (c.map₁.comp (b.map₁.comp q.hom₁.toAlgHom))
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, q.comm₁, ← AlgHom.comp_assoc b.map, b.comm₁,
        AlgHom.comp_assoc, ← AlgHom.comp_assoc c.map, c.comm₁, AlgHom.comp_assoc]
    · rw [V.ι₁.map_algebraMap]
      simp
    · rw [coe_mapTwisted, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply]
      exact congrArg (fun f ↦ pointsMap k _ f _) c.comm₁.symm
  have key (s : A) : ∃ a : TwoChartTorsor.Hom ((Polynomial.aeval s).restrictScalars k) V W',
      (a.map₀.comp c.map₀ = AlgHom.id k _ ∧ a.map₁.comp c.map₁ = AlgHom.id k _) ∧
      a.map₀.comp κ₀.toAlgHom = E.P₀.act (b.map₀.comp q.hom₀.toAlgHom)
        (contract T l (algebraMap (A ⊗[k] C.A₀) W'.P₀.A (s ⊗ₜ 1)) u₀) ∧
      a.map₁.comp κ₁.toAlgHom = E.P₁.act (b.map₁.comp q.hom₁.toAlgHom)
        (contract T l (algebraMap (A ⊗[k] C.A₁) W'.P₁.A (s ⊗ₜ 1)) u₁) := by
    obtain ⟨a, ⟨p₀, p₁, -⟩, -⟩ := c.existsUnique_factor (χ' := AlgHom.id k A)
      (χ := (Polynomial.aeval s).restrictScalars k) (fun r ↦ by simp) (TwoChartTorsor.Hom.id W')
    refine ⟨a, ⟨p₀, p₁⟩, ?_, ?_⟩
    · rw [e₀, comp_act_contract _ (c := c.hom₀.toAlgHom) p₀, a.map_algebraMap₀,
        Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, Polynomial.aeval_X, map_one]
      rfl
    · rw [e₁, comp_act_contract _ (c := c.hom₁.toAlgHom) p₁, a.map_algebraMap₁,
        Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, Polynomial.aeval_X, map_one]
      rfl
  obtain ⟨a₀, p₀, z₀, z₁⟩ := key 0
  obtain ⟨a₁, p₁, o₀, o₁⟩ := key 1
  refine ⟨b, V, c, a₀, a₁, ⟨κ₀, κ₁, κ, comm₀, comm₁⟩, p₀, p₁, ⟨z₀.trans ?_, z₁.trans ?_⟩,
    o₀.trans ?_, o₁.trans ?_⟩
  · rw [zero_tmul, map_zero, contract_zero_eq T l hl, u₀.2.1, map_one, AffineTorsor.act_one]
  · rw [zero_tmul, map_zero, contract_zero_eq T l hl, u₁.2.1, map_one, AffineTorsor.act_one]
  · rw [← Algebra.TensorProduct.one_def, map_one, contract_one_left, h₀]
  · rw [← Algebra.TensorProduct.one_def, map_one, contract_one_left, h₁]

end MainEquivalence
