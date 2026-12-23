/-
Chains on moduli spaces of surfaces as chains on classes of oriented families.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.OrientedFamily
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.RelativeLines
import Canon.StatementNotions.OpenModuli.ModuliComplex

/-!
# Chains on moduli spaces and classes of families

The chains on the moduli spaces of surfaces are the chains on the oriented simplicial sets of the
classes of families.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceChains.equiv`: the comparison of chains.
-/

open CategoryTheory Simplicial ChainFactorization Finsupp Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

variable {L K : Type u} [CommRing K] {d e e' : ℤ} {m n : ℕ}

namespace TwistedSimplex

variable {α β : OpenBoundary L}

/-- The section as an element of the line of the cohomology relative to the outgoing collars. -/
def line (x : TwistedSimplex (det K d α β) n e) : pairLine K d x.1.toOpen.outgoingPart :=
  x.1.relativeEquiv (x.2 : x.1.detSections K d e).1

theorem exists_line_eq (x : TwistedSimplex (det K d α β) n e) :
    ∃ (o : x.1.toOpen.DetOrientation) (r : K), x.line = r • o.power K d :=
  (nonempty_detOrientation x.1.toOpen).elim fun o => ⟨o, exists_eq_smul_power _ o⟩

theorem eq_zero_of_ne {x : TwistedSimplex (det K d α β) n e} {o : x.1.toOpen.DetOrientation} {r : K}
    (h : x.line = r • o.power K d) (he : e ≠ d * x.1.degree) : r = 0 :=
  eq_of_smul_power_eq (h.symm.trans ((congrArg x.1.relativeEquiv
    ((x.2 : x.1.detSections K d e).2 he)).trans
      (x.1.relativeEquiv.map_zero.trans (zero_smul K _).symm)))

/-- An oriented family with the power of its orientation as a section. -/
abbrev ofOriented (x : OrientedFamily α β n) : TwistedSimplex (det K d α β) n (d * x.1.degree) :=
  ⟨x.1, (⟨x.1.relativeEquiv.symm (x.2.power K d), fun h => absurd rfl h⟩ :
    x.1.detSections K d _)⟩

theorem line_smul_add (X : OpenClosedFamily α.1 β.1 n) (r : K)
    (s t : (detSystem K d α.1 β.1).obj (.op X.simplex) e) :
    line (⟨X, r • s + t⟩ : TwistedSimplex (det K d α β) n e) = r • line ⟨X, s⟩ + line ⟨X, t⟩ :=
  (X.relativeEquiv.map_add _ _).trans (congrArg (· + _) (X.relativeEquiv.map_smul r _))

theorem line_eq_zero_iff {x : TwistedSimplex (det K d α β) n e} : x.line = 0 ↔ x.2 = 0 :=
  x.1.relativeEquiv.map_eq_zero_iff.trans ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

theorem line_ofOriented (x : OrientedFamily α β n) :
    (ofOriented (K := K) (d := d) x).line = (1 : K) • x.2.power K d :=
  (x.1.relativeEquiv.apply_symm_apply _).trans (one_smul K _).symm

theorem line_map {X : OpenClosedFamily α.1 β.1 m} {y : TwistedSimplex (det K d α β) n e}
    (f : X.simplex ⟶ y.1.simplex) {o : y.1.toOpen.DetOrientation} {r : K}
    (h : y.line = r • o.power K d) :
    line (⟨X, (detSystem K d α.1 β.1).map f.op e y.2⟩ : TwistedSimplex (det K d α β) m e) =
      r • PairOrientation.power K d (o.pull (ModuliSimplex.total f) (ModuliSimplex.mapsTo_total f)
        (ModuliSimplex.bijective_total f)) :=
  (OpenClosedFamily.relativeEquiv_map f y.2).trans
    (PairOrientation.pull_smul_power (ModuliSimplex.bijective_total f) h)

theorem line_comap (θ : Fin (m + 1) → Fin (n + 1)) {x : TwistedSimplex (det K d α β) n e}
    {o : x.1.toOpen.DetOrientation} {r : K} (h : x.line = r • o.power K d) :
    (x.comap θ).line = r • (o.comap θ).power K d :=
  line_map (ModuliSimplex.proj θ x.1) h

theorem surfaceChain_zero {α β : OpenClosedBoundary L} {E : LocalSystem K α β}
    (X : OpenClosedFamily α β n) : surfaceChain (⟨X, 0⟩ : TwistedSimplex E n e) = 0 := by
  have h := SurfaceChains.surfaceChain_smul_add (E := E) (e := e) X 1 0 0
  rwa [smul_zero, add_zero, one_smul, left_eq_add] at h

theorem surfaceChain_smul {α β : OpenClosedBoundary L} {E : LocalSystem K α β}
    (X : OpenClosedFamily α β n) (r : K) (s : E.1.obj (.op X.simplex) e) :
    surfaceChain (⟨X, r • s⟩ : TwistedSimplex E n e) = r • surfaceChain ⟨X, s⟩ := by
  have h := SurfaceChains.surfaceChain_smul_add (E := E) X r s 0
  rwa [surfaceChain_zero, add_zero, add_zero] at h

theorem surfaceChain_eq_smul (x : TwistedSimplex (det K d α β) n e) {o : x.1.toOpen.DetOrientation}
    {r : K} (h : x.line = r • o.power K d) :
    surfaceChain x = r • surfaceChain (ofOriented (K := K) (d := d) ⟨x.1, o⟩) := by
  obtain ⟨X, s⟩ := x
  by_cases he : e = d * X.degree
  · subst he
    refine (congrArg (fun s => surfaceChain (⟨X, s⟩ : TwistedSimplex (det K d α β) n _))
      (Subtype.ext ((X.relativeEquiv.eq_symm_apply.2 h).trans
        (X.relativeEquiv.symm.map_smul r _)))).trans (surfaceChain_smul X r (ofOriented ⟨X, o⟩).2)
  · have hs : s = 0 := Subtype.ext ((s : X.detSections K d e).2 he)
    rw [eq_zero_of_ne h he, hs, surfaceChain_zero, zero_smul]

variable {α β : OpenBoundary L}

theorem smul_chain_eq {X : OpenClosedFamily α.1 β.1 n} {o o' : X.toOpen.DetOrientation} {r r' : K}
    (h : r • o.power K d = r' • o'.power K d) : r • chain K d (OrientedFamily.cls ⟨X, o⟩) =
      r' • chain K d (OrientedFamily.cls ⟨X, o'⟩) := by
  rcases eq_or_eq_neg o o' with rfl | rfl
  · rw [eq_of_smul_power_eq h]
  · have h' : r * ((d.negOnePow : ℤ) : K) = r' := eq_of_smul_power_eq
      ((mul_smul _ _ _).trans ((congrArg (r • ·) o'.power_neg.symm).trans h))
    rw [← OrientedFamily.reverse_cls ⟨X, o'⟩, chain_reverse, smul_smul, h']

/-- The chain of classes of a simplex with a section. -/
def toChain (x : TwistedSimplex (det K d α β) n e) : ((surfaceCategory L).hom α β).Chains K d :=
  x.exists_line_eq.choose_spec.choose •
    chain K d (OrientedFamily.cls ⟨x.1, x.exists_line_eq.choose⟩)

theorem toChain_eq {x : TwistedSimplex (det K d α β) n e} {o : x.1.toOpen.DetOrientation} {r : K}
    (h : x.line = r • o.power K d) : x.toChain = r • chain K d (OrientedFamily.cls ⟨x.1, o⟩) :=
  smul_chain_eq (x.exists_line_eq.choose_spec.choose_spec.symm.trans h)

theorem cls_pull_total {X Y : OpenClosedFamily α.1 β.1 n} (f : X.simplex ⟶ Y.simplex)
    (hf : f.1.1 = id) (o : Y.toOpen.DetOrientation) : OrientedFamily.cls ⟨X, o.pull
      (ModuliSimplex.total f) (ModuliSimplex.mapsTo_total f) (ModuliSimplex.bijective_total f)⟩ =
        OrientedFamily.cls ⟨Y, o⟩ := by
  have h : X.IsIso Y f.1.2 ∧ ∀ q, ModuliSimplex.total f q = (q.1, f.1.2 q.1 q.2) := by
    obtain ⟨⟨θ, φ⟩, h⟩ := f
    obtain rfl : θ = id := hf
    exact ⟨h.trans (OpenClosedFamily.isIso_of_eq Y.comap_id),
      fun q => Prod.ext (simplexMap_id q.1) rfl⟩
  exact OrientedFamily.cls_eq_cls.2 ⟨f.1.2, OpenClosedFamily.isIso_toOpen_iff.2 h.1,
    ModuliSimplex.total f, h.2, ModuliSimplex.mapsTo_total f, ModuliSimplex.bijective_total f, rfl⟩

theorem toChain_eq_of_isIso {x y : TwistedSimplex (det K d α β) n e} (h : x.IsIso y) :
    x.toChain = y.toChain := by
  obtain ⟨X, s⟩ := x
  obtain ⟨f, hf, rfl⟩ : ∃ f : X.simplex ⟶ y.1.simplex, f.1.1 = id ∧
    (detSystem K d α.1 β.1).map f.op e y.2 = s := h
  obtain ⟨o, r, hr⟩ := y.exists_line_eq
  rw [toChain_eq hr, ← cls_pull_total f hf]
  exact toChain_eq (line_map f hr)

theorem toChain_comap (θ : Fin (m + 1) → Fin (n + 1)) {x : TwistedSimplex (det K d α β) n e}
    {o : x.1.toOpen.DetOrientation} {r : K} (h : x.line = r • o.power K d) : (x.comap θ).toChain =
      r • chain K d (OrientedFamily.cls ⟨x.1.comap θ, o.comap θ⟩) :=
  toChain_eq (x := x.comap θ) (line_comap θ h)

theorem toChain_degenerate (i : Fin (n + 1)) (x : TwistedSimplex (det K d α β) n e) :
    (x.comap i.predAbove).toChain = 0 := by
  obtain ⟨o, r, h⟩ := x.exists_line_eq
  have := ((surfaceCategory L).hom α β).simplices.σ_mem_degenerate i (OrientedFamily.cls ⟨x.1, o⟩)
  rw [toChain_comap i.predAbove h, ← OrientedFamily.σ_cls i ⟨x.1, o⟩, chain_degenerate this,
    smul_zero]

theorem eq_add_smul {M : Type*} [AddCommGroup M] [Module K M] {x y z p : M} {r a b : K}
    (h : z = r • x + y) (ha : x = a • p) (hb : y = b • p) : z = (r * a + b) • p := by
  rw [h, ha, hb, smul_smul, ← add_smul]

theorem toChain_smul_add (X : OpenClosedFamily α.1 β.1 n) (r : K)
    (s t : (detSystem K d α.1 β.1).obj (.op X.simplex) e) :
    toChain (⟨X, r • s + t⟩ : TwistedSimplex (det K d α β) n e) =
      r • toChain ⟨X, s⟩ + toChain ⟨X, t⟩ := by
  obtain ⟨o⟩ := nonempty_detOrientation X.toOpen
  obtain ⟨a, ha⟩ := exists_eq_smul_power (line ⟨X, s⟩) o
  obtain ⟨b, hb⟩ := exists_eq_smul_power (line ⟨X, t⟩) o
  have h : line ⟨X, r • s + t⟩ = (r * a + b) • o.power K d :=
    eq_add_smul (line_smul_add X r s t) ha hb
  rw [toChain_eq ha, toChain_eq hb, toChain_eq h, smul_smul, ← add_smul]

end TwistedSimplex

namespace SurfaceChains

open TwistedSimplex

variable {α β : OpenBoundary L}

theorem chainRelations_le_ker : chainRelations (det K d α β) ≤ LinearMap.ker
    (linearCombination K fun x : Σ n e, TwistedSimplex (det K d α β) n e => x.2.2.toChain) := by
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨n, e, x, y, h, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
  · simp [toChain_eq_of_isIso h]
  · simp [toChain_degenerate i x]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul,
      linearCombination_single, one_smul]
    exact sub_eq_zero.2 (toChain_smul_add X r s t)

/-- The chains of classes that chains on the moduli space give. -/
def toClassChains : SurfaceChains (det K d α β) →ₗ[K] ((surfaceCategory L).hom α β).Chains K d :=
  lift (fun x => x.2.2.toChain) chainRelations_le_ker

theorem toClassChains_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    toClassChains (surfaceChain x) = x.toChain := lift_surfaceChain _ x

theorem exists_pull_total_eq {X : OpenClosedFamily α.1 β.1 n} {o : X.toOpen.DetOrientation}
    {y : OrientedFamily α β n} (h : OrientedFamily.cls ⟨X, o⟩ = y.cls) :
    ∃ f : X.simplex ⟶ y.1.simplex, f.1.1 = id ∧ y.2.pull (ModuliSimplex.total f)
      (ModuliSimplex.mapsTo_total f) (ModuliSimplex.bijective_total f) = o := by
  obtain ⟨φ, hφ, g, hg, hm, hb, ho⟩ := OrientedFamily.cls_eq_cls.1 h
  let f : X.simplex ⟶ y.1.simplex :=
    ⟨(id, φ), (OpenClosedFamily.isIso_toOpen_iff.1 hφ).trans
      (OpenClosedFamily.isIso_of_eq y.1.comap_id.symm)⟩
  have e : ModuliSimplex.total f = g := ContinuousMap.ext fun q => by
    rw [hg]
    exact Prod.ext (simplexMap_id q.1) rfl
  exact ⟨f, rfl, (PairOrientation.pull_congr e y.2).trans ho⟩

/-- The pullback of an oriented family along an isomorphism. -/
abbrev pullOriented (y : OrientedFamily α β n) {X : OpenClosedFamily α.1 β.1 n}
    (f : X.simplex ⟶ y.1.simplex) : TwistedSimplex (det K d α β) n (d * y.1.degree) :=
  ⟨X, (detSystem K d α.1 β.1).map f.op _ (ofOriented y).2⟩

theorem line_pullOriented (y : OrientedFamily α β n) {X : OpenClosedFamily α.1 β.1 n}
    (f : X.simplex ⟶ y.1.simplex) : (pullOriented (K := K) (d := d) y f).line = (1 : K) •
      PairOrientation.power K d (y.2.pull (ModuliSimplex.total f) (ModuliSimplex.mapsTo_total f)
        (ModuliSimplex.bijective_total f)) :=
  line_map (y := ofOriented y) f (line_ofOriented y)

theorem surfaceChain_ofOriented_eq {x y : OrientedFamily α β n} (h : x.cls = y.cls) :
    surfaceChain (ofOriented (K := K) (d := d) x) = surfaceChain (ofOriented y) := by
  obtain ⟨X, o⟩ := x
  obtain ⟨f, hf, rfl⟩ := exists_pull_total_eq h
  have h₁ := surfaceChain_eq_smul (pullOriented (K := K) (d := d) y f) (line_pullOriented y f)
  rw [one_smul] at h₁
  exact h₁.symm.trans (surfaceChain_eq_of_isIso ⟨f, hf, rfl⟩)

theorem surfaceChain_ofOriented_neg (X : OpenClosedFamily α.1 β.1 n) (o : X.toOpen.DetOrientation) :
    surfaceChain (ofOriented (K := K) (d := d) ⟨X, -o⟩) =
      ((d.negOnePow : ℤ) : K) • surfaceChain (ofOriented (K := K) (d := d) ⟨X, o⟩) :=
  surfaceChain_eq_smul (ofOriented ⟨X, -o⟩)
    ((X.relativeEquiv.apply_symm_apply _).trans o.power_neg)

theorem surfaceChain_ofOriented_comap (θ : Fin (m + 1) → Fin (n + 1))
    (X : OpenClosedFamily α.1 β.1 n) (o : X.toOpen.DetOrientation) :
    surfaceChain ((ofOriented (K := K) (d := d) ⟨X, o⟩).comap θ) =
      surfaceChain (ofOriented (K := K) (d := d) ⟨X.comap θ, o.comap θ⟩) := by
  have h := surfaceChain_eq_smul ((ofOriented (K := K) (d := d) ⟨X, o⟩).comap θ)
    (line_comap θ (line_ofOriented ⟨X, o⟩))
  rwa [one_smul] at h

theorem surfaceChain_reverse (σ : ((surfaceCategory L).hom α β).simplices _⦋n⦌) :
    surfaceChain (ofOriented (K := K) (d := d) (surjInv OrientedFamily.cls_surjective
      (((surfaceCategory L).hom α β).reverse σ))) = ((d.negOnePow : ℤ) : K) •
        surfaceChain (ofOriented (K := K) (d := d) (surjInv OrientedFamily.cls_surjective σ)) := by
  rw [← surfaceChain_ofOriented_neg]
  refine surfaceChain_ofOriented_eq ?_
  refine (surjInv_eq OrientedFamily.cls_surjective _).trans ?_
  rw [← OrientedFamily.reverse_cls (surjInv OrientedFamily.cls_surjective σ),
    surjInv_eq OrientedFamily.cls_surjective]

theorem surfaceChain_eq_zero {σ : ((surfaceCategory L).hom α β).simplices _⦋n⦌}
    (h : σ ∈ ((surfaceCategory L).hom α β).simplices.degenerate n) :
    surfaceChain (ofOriented (K := K) (d := d) (surjInv OrientedFamily.cls_surjective σ)) = 0 := by
  cases n with
  | zero => simp at h
  | succ n =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
    obtain ⟨i, σ, rfl⟩ := h
    obtain ⟨⟨X, o⟩, rfl⟩ := OrientedFamily.cls_surjective σ
    refine (surfaceChain_ofOriented_eq ?_).trans
      ((surfaceChain_ofOriented_comap i.predAbove X o).symm.trans (surfaceChain_degenerate i _))
    rw [surjInv_eq OrientedFamily.cls_surjective, OrientedFamily.σ_cls]

/-- The chains on the moduli space that chains of classes give. -/
def ofClassChains : ((surfaceCategory L).hom α β).Chains K d →ₗ[K] SurfaceChains (det K d α β) :=
  OrientedSimplicialSet.lift
    (fun _ σ => surfaceChain (ofOriented (surjInv OrientedFamily.cls_surjective σ)))
    (fun _ => surfaceChain_reverse) fun _ _ => surfaceChain_eq_zero

theorem ofClassChains_chain (x : OrientedFamily α β n) :
    ofClassChains (chain K d x.cls) = surfaceChain (ofOriented x) :=
  (lift_chain _ _ _ _).trans (surfaceChain_ofOriented_eq (surjInv_eq _ _))

theorem toClassChains_ofOriented (x : OrientedFamily α β n) :
    toClassChains (surfaceChain (ofOriented x)) = chain K d x.cls := by
  have h : (ofOriented (K := K) (d := d) x).toChain = (1 : K) • chain K d x.cls :=
    toChain_eq (x := ofOriented x) (line_ofOriented x)
  rw [toClassChains_surfaceChain, h, one_smul]

theorem hom_ext_ofOriented {M : Type*} [AddCommGroup M] [Module K M]
    {f g : SurfaceChains (det K d α β) →ₗ[K] M} (h : ∀ {n : ℕ} (x : OrientedFamily α β n),
      f (surfaceChain (ofOriented x)) = g (surfaceChain (ofOriented x))) : f = g :=
  hom_ext fun x => by
    obtain ⟨o, r, hr⟩ := x.exists_line_eq
    rw [surfaceChain_eq_smul x hr, map_smul, map_smul, h]

variable (K d α β) in
/-- The chains on the moduli space as chains on the oriented simplicial set of classes. -/
def equiv : SurfaceChains (det K d α β) ≃ₗ[K] ((surfaceCategory L).hom α β).Chains K d :=
  .ofLinearMap toClassChains ofClassChains
    (chains_ext fun σ => by
      obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
      exact (congrArg toClassChains (ofClassChains_chain x)).trans (toClassChains_ofOriented x))
    (hom_ext_ofOriented fun x =>
      (congrArg ofClassChains (toClassChains_ofOriented x)).trans (ofClassChains_chain x))

theorem equiv_surfaceChain (x : TwistedSimplex (det K d α β) n e) :
    equiv K d α β (surfaceChain x) = x.toChain := toClassChains_surfaceChain x

end SurfaceChains

end StatementNotions.OpenModuli

