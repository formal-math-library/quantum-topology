/-
Exact sequences of coefficients of chains on the moduli spaces of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Classes
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ExchangedDiscs

/-!
# Chains with coefficients in several local systems

Maps of local systems give maps of chains.  A short exact sequence of local systems over a field of
characteristic zero gives a short exact sequence of complexes of chains, if the automorphisms of
surfaces act through finite sets of maps, as they do on the determinant lines.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceChains.map`: the maps of chains.

## Main statements

* `StatementNotions.OpenModuli.SurfaceChains.injective_map`
* `StatementNotions.OpenModuli.SurfaceChains.exact_map`
* `StatementNotions.OpenModuli.SurfaceChains.surjective_map`
* `StatementNotions.OpenModuli.finite_setOf_detSystem_map`
-/

open CategoryTheory ChainFactorization Function Opposite Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Inverses

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- A map of simplices that keeps the vertices has an inverse. -/
theorem ModuliSimplex.exists_comp_eq_id {X Y : OpenClosedFamily α β n}
    (f : X.simplex ⟶ Y.simplex) (hf : f.1.1 = id) :
    ∃ g : Y.simplex ⟶ X.simplex, g.1.1 = id ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨ψ, hψ, h⟩ := (isIso_of_eq_id f hf).exists_symm
  refine ⟨⟨(id, ψ), hψ.trans (OpenClosedFamily.isIso_of_eq X.comap_id.symm)⟩, rfl, ?_⟩
  exact Subtype.ext (Prod.ext hf (funext fun b => funext fun y =>
    (congrArg (fun b => f.1.2 b (ψ _ y)) (simplexMap_id b)).trans (h b y)))

end Inverses

namespace SurfaceChains

section Maps

variable {L K : Type u} [CommRing K] {α β : OpenClosedBoundary L} {E F : LocalSystem K α β}
  {n : ℕ} {e : ℤ}

variable (E e) in
/-- The chains with a given family of surfaces are linear in the section. -/
def ofSection (X : OpenClosedFamily α β n) : E.1.obj (op X.simplex) e →ₗ[K] SurfaceChains E where
  toFun s := surfaceChain ⟨X, s⟩
  map_add' s t := by
    have h := surfaceChain_smul_add X (1 : K) s t
    rwa [one_smul, one_smul] at h
  map_smul' r s := TwistedSimplex.surfaceChain_smul X r s

theorem ofSection_map {X Y : OpenClosedFamily α β n} (f : X.simplex ⟶ Y.simplex)
    (hf : f.1.1 = id) (t) : ofSection E e X (E.1.map f.op e t) = ofSection E e Y t :=
  surfaceChain_eq_of_isIso ⟨f, hf, rfl⟩

theorem ofSection_comap_predAbove (i : Fin (n + 1)) (X : OpenClosedFamily α β n) (s) :
    ofSection E e (X.comap i.predAbove) s = 0 := by
  obtain ⟨t, rfl⟩ := (E.2 (ModuliSimplex.proj i.predAbove X) e).2 s
  exact surfaceChain_degenerate i ⟨X, t⟩

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The map of chains that linear functions of sections give, if they respect isomorphisms and
vanish on degenerate families. -/
def liftSections
    (v : ∀ {n : ℕ} (e : ℤ) (X : OpenClosedFamily α β n), E.1.obj (op X.simplex) e →ₗ[K] M)
    (h : ∀ {n} {X Y : OpenClosedFamily α β n} (f : X.simplex ⟶ Y.simplex) (e t), f.1.1 = id →
      v e X (E.1.map f.op e t) = v e Y t)
    (h0 : ∀ {n} (i : Fin (n + 1)) (X : OpenClosedFamily α β n) (e s),
      v e (X.comap i.predAbove) s = 0) : SurfaceChains E →ₗ[K] M :=
  lift (fun x => v x.2.1 x.2.2.1 x.2.2.2) (Submodule.span_le.2 (by
    rintro _ ((⟨n, e, ⟨X, s⟩, ⟨Y, t⟩, ⟨f, hf, hs⟩, rfl⟩ | ⟨n, e, i, ⟨X, s⟩, rfl⟩) |
      ⟨n, e, X, s, t, r, rfl⟩)
    · have h1 : v e X s = v e Y t := (congrArg _ hs.symm).trans (h f e t hf)
      simp [h1]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
      exact h0 i X e _
    · simp))

theorem liftSections_ofSection
    {v : ∀ {n : ℕ} (e : ℤ) (X : OpenClosedFamily α β n), E.1.obj (op X.simplex) e →ₗ[K] M} {h h0}
    (X : OpenClosedFamily α β n) (s) : liftSections v h h0 (ofSection E e X s) = v e X s :=
  lift_surfaceChain _ _

theorem hom_ext_ofSection {f g : SurfaceChains E →ₗ[K] M}
    (h : ∀ {n e} (X : OpenClosedFamily α β n) s, f (ofSection E e X s) = g (ofSection E e X s)) :
    f = g :=
  hom_ext fun x => h x.1 x.2

theorem app_map_apply (φ : E.1 ⟶ F.1) {X Y : ModuliSimplex α β} (f : X ⟶ Y)
    (s : E.1.obj (op Y) e) :
    φ.app (op X) e (E.1.map f.op e s) = F.1.map f.op e (φ.app (op Y) e s) :=
  ConcreteCategory.congr_hom (congrFun (φ.naturality f.op) e) s

/-- The map of chains that a map of local systems gives. -/
def map (φ : E.1 ⟶ F.1) : SurfaceChains E →ₗ[K] SurfaceChains F :=
  liftSections (fun e X => ofSection F e X ∘ₗ (φ.app (op X.simplex) e).hom)
    (fun f _ t hf => (congrArg _ (app_map_apply φ f t)).trans (ofSection_map f hf _))
    fun i X _ _ => ofSection_comap_predAbove i X _

theorem map_ofSection (φ : E.1 ⟶ F.1) (X : OpenClosedFamily α β n) (s) :
    map φ (ofSection E e X s) = ofSection F e X (φ.app _ e s) :=
  liftSections_ofSection X s

theorem map_boundary (φ : E.1 ⟶ F.1) (c : SurfaceChains E) :
    map φ (boundary E c) = boundary F (map φ c) := by
  refine LinearMap.congr_fun (f := map φ ∘ₗ boundary E) (g := boundary F ∘ₗ map φ)
    (hom_ext_ofSection fun {n e} X s => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_ofSection]
  refine (congrArg _ (boundary_surfaceChain ⟨X, s⟩)).trans (.trans ?_
    (boundary_surfaceChain (E := F) ⟨X, φ.app _ e s⟩).symm)
  cases n with
  | zero => exact map_zero _
  | succ n =>
    rw [faceSum, faceSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg _ ((map_ofSection φ _ _).trans (congrArg _ (app_map_apply φ _ s)))

end Maps

section Exactness

variable {L K : Type u} [Field K] {α β : OpenClosedBoundary L} {E F G : LocalSystem K α β}

/-- A right exact sequence of local systems gives an exact sequence of chains. -/
theorem exact_map {φ : E.1 ⟶ F.1} {ψ : F.1 ⟶ G.1} (h : ∀ X e, Exact (φ.app X e) (ψ.app X e))
    (hψ : ∀ X e, Surjective (ψ.app X e)) : Exact (map φ) (map ψ) := by
  let q := (LinearMap.range (map φ)).mkQ
  have hq {n e} (X : OpenClosedFamily α β n) {s t} (hs : ψ.app (op X.simplex) e s = ψ.app _ e t) :
      q (ofSection F e X s) = q (ofSection F e X t) := by
    obtain ⟨u, hu⟩ := (h _ e (s - t)).1 ((map_sub _ _ _).trans (sub_eq_zero.2 hs))
    refine (Submodule.Quotient.eq _).2 ⟨ofSection E e X u, ?_⟩
    rw [map_ofSection, hu, map_sub]
  choose r hr using fun X e =>
    (ψ.app X e).hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hψ X e))
  have hr' X e s : ψ.app X e (r X e s) = s := LinearMap.congr_fun (hr X e) s
  let θ : SurfaceChains G →ₗ[K] _ := liftSections (fun e X => q ∘ₗ ofSection F e X ∘ₗ r _ e)
    (fun f e t hf => by
      refine (hq _ ?_).trans (congrArg q (ofSection_map f hf (r _ e t)))
      rw [hr', app_map_apply, hr'])
    fun i X e s => (congrArg q (ofSection_comap_predAbove i X _)).trans (map_zero q)
  have hθ : θ ∘ₗ map ψ = q := hom_ext_ofSection fun X s => by
    rw [LinearMap.comp_apply, map_ofSection]
    exact (liftSections_ofSection X _).trans (hq X (hr' _ _ _))
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · have h1 := LinearMap.congr_fun hθ y
    rw [LinearMap.comp_apply, hy, map_zero] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  · rintro ⟨x, rfl⟩
    refine LinearMap.congr_fun (f := map ψ ∘ₗ map φ) (g := 0)
      (hom_ext_ofSection fun X s => ?_) x
    rw [LinearMap.comp_apply, map_ofSection, map_ofSection, (h _ _).apply_apply_eq_zero, map_zero,
      LinearMap.zero_apply]

theorem surjective_map {φ : E.1 ⟶ F.1} (h : ∀ X e, Surjective (φ.app X e)) :
    Surjective (map φ) := by
  rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
  refine hom_ext_ofSection fun X s => (Submodule.Quotient.mk_eq_zero _).2 ?_
  obtain ⟨t, rfl⟩ := h _ _ s
  exact ⟨ofSection E _ X t, map_ofSection φ X t⟩

/-- An injective map of local systems gives an injective map of chains over a field of
characteristic zero, if the automorphisms of surfaces act through finite sets of maps. -/
theorem injective_map [CharZero K] {φ : E.1 ⟶ F.1} (h : ∀ X e, Injective (φ.app X e))
    (hF : ∀ {n} (X : OpenClosedFamily α β n) (e : ℤ), {T : F.1.obj (op X.simplex) e →ₗ[K] _ |
      ∃ f : X.simplex ⟶ X.simplex, f.1.1 = id ∧ (F.1.map f.op e).hom = T}.Finite) :
    Injective (map φ) := by
  classical
  choose p hp using fun X e => (φ.app X e).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h X e))
  have hp' X e s : p X e (φ.app X e s) = s := LinearMap.congr_fun (hp X e) s
  -- the maps of the isomorphisms from `R` to `X`
  have hF' {n} (e : ℤ) (R X : OpenClosedFamily α β n) : {T : F.1.obj (op X.simplex) e →ₗ[K]
      F.1.obj (op R.simplex) e | ∃ f : R.simplex ⟶ X.simplex, f.1.1 = id ∧
        (F.1.map f.op e).hom = T}.Finite := by
    by_cases h0 : ∃ f : R.simplex ⟶ X.simplex, f.1.1 = id
    · obtain ⟨f, hf⟩ := h0
      obtain ⟨g, hg, e0⟩ := ModuliSimplex.exists_comp_eq_id f hf
      refine ((hF R e).image (· ∘ₗ (F.1.map f.op e).hom)).subset ?_
      rintro _ ⟨f', hf', rfl⟩
      refine ⟨_, ⟨f' ≫ g, (congrArg₂ (· ∘ ·) hg hf' :), rfl⟩, LinearMap.ext fun t => ?_⟩
      refine (map_map_apply F.1 (f' ≫ g) f t).trans ?_
      rw [Category.assoc, e0, Category.comp_id]
    · exact Set.finite_empty.subset fun T ⟨f, hf, _⟩ => h0 ⟨f, hf⟩
  let S {n} (e : ℤ) (R X : OpenClosedFamily α β n) := (hF' e R X).toFinset
  have hS {n} {e : ℤ} {R X : OpenClosedFamily α β n} {T} :
      T ∈ S e R X ↔ ∃ f : R.simplex ⟶ X.simplex, f.1.1 = id ∧ (F.1.map f.op e).hom = T :=
    (hF' e R X).mem_toFinset
  -- the average over the isomorphisms from `R` to `X`
  let w {n} (e : ℤ) (R X : OpenClosedFamily α β n) :
      F.1.obj (op X.simplex) e →ₗ[K] SurfaceChains E :=
    ((S e R X).card : K)⁻¹ • ∑ T ∈ S e R X, ofSection E e R ∘ₗ p _ e ∘ₗ T
  have hw {n} (e : ℤ) (R : OpenClosedFamily α β n) {X Y : OpenClosedFamily α β n}
      (f : X.simplex ⟶ Y.simplex) (hf : f.1.1 = id) :
      w e R X ∘ₗ (F.1.map f.op e).hom = w e R Y := by
    have hi : Injective fun T : F.1.obj (op X.simplex) e →ₗ[K] F.1.obj (op R.simplex) e =>
        T ∘ₗ (F.1.map f.op e).hom := fun T T' h =>
      (LinearMap.cancel_right (F.2 f e).2).1 h
    have hT : (S e R X).image (fun T => T ∘ₗ (F.1.map f.op e).hom) = S e R Y := by
      ext T
      rw [Finset.mem_image, hS]
      constructor
      · rintro ⟨T, hT, rfl⟩
        obtain ⟨g, hg, rfl⟩ := hS.1 hT
        exact ⟨g ≫ f, (congrArg₂ (· ∘ ·) hf hg :), LinearMap.ext fun t =>
          (map_map_apply F.1 g f t).symm⟩
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨f', hf', e'⟩ := ModuliSimplex.exists_comp_eq_id f hf
        refine ⟨_, hS.2 ⟨g ≫ f', (congrArg₂ (· ∘ ·) hf' hg :), rfl⟩, LinearMap.ext fun t => ?_⟩
        refine (map_map_apply F.1 (g ≫ f') f t).trans ?_
        rw [Category.assoc, e', Category.comp_id]
    have h1 : w e R Y = ((S e R Y).card : K)⁻¹ • ∑ T ∈ S e R Y, ofSection E e R ∘ₗ p _ e ∘ₗ T := rfl
    rw [h1, ← hT, Finset.card_image_of_injective _ hi, Finset.sum_image fun _ _ _ _ h => hi h]
    ext t
    simp [w]
  let s (n : ℕ) : Setoid (OpenClosedFamily α β n) :=
    { r := fun X Y => ∃ f : X.simplex ⟶ Y.simplex, f.1.1 = id
      iseqv := ⟨fun X => ⟨𝟙 _, rfl⟩,
        fun ⟨f, hf⟩ => (ModuliSimplex.exists_comp_eq_id f hf).imp fun _ h => h.1,
        fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f ≫ g, (congrArg₂ (· ∘ ·) hg hf :)⟩⟩ }
  let R {n} (X : OpenClosedFamily α β n) : OpenClosedFamily α β n := (Quotient.mk (s n) X).out
  have hR {n} (X : OpenClosedFamily α β n) : ∃ f : (R X).simplex ⟶ X.simplex, f.1.1 = id :=
    (s n).iseqv.symm ((s n).iseqv.symm (Quotient.mk_out (s := s n) X))
  let ρ : SurfaceChains F →ₗ[K] SurfaceChains E :=
    liftSections (fun e X => w e (R X) X) (fun {n X Y} f e t hf => by
      have h1 : R X = R Y := congrArg Quotient.out (Quotient.sound (s := s n) ⟨f, hf⟩)
      rw [h1]
      exact LinearMap.congr_fun (hw e (R Y) f hf) t) fun i X e t => by
      obtain ⟨f, hf⟩ := hR (X.comap i.predAbove)
      have h0 (t) : ofSection E e (R (X.comap i.predAbove)) t = 0 := by
        obtain ⟨t, rfl⟩ := (E.2 f e).2 t
        exact (ofSection_map f hf t).trans (ofSection_comap_predAbove i X t)
      simp [w, h0]
  have hρ : ρ ∘ₗ map φ = .id := hom_ext_ofSection fun {n e} X t => by
    rw [LinearMap.comp_apply, map_ofSection]
    refine (liftSections_ofSection X _).trans ?_
    have h1 : ∀ T ∈ S e (R X) X, ofSection E e (R X) (p _ e (T (φ.app _ e t))) =
        ofSection E e X t := fun T hT => by
      obtain ⟨f, hf, rfl⟩ := hS.1 hT
      exact (congrArg _ ((congrArg _ (app_map_apply φ f t).symm).trans (hp' _ e _))).trans
        (ofSection_map f hf t)
    have h2 : ((S e (R X) X).card : K) ≠ 0 :=
      let ⟨f, hf⟩ := hR X
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hS.2 ⟨f, hf, rfl⟩))
    simp only [w, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ h2]
    rfl
  exact Function.LeftInverse.injective (g := ρ) fun x => LinearMap.congr_fun hρ x

end Exactness

end SurfaceChains

section Determinants

variable {L K : Type u} [CommRing K] {α β : OpenClosedBoundary L}

/-- Automorphisms of surfaces act on the determinant lines by signs. -/
theorem finite_setOf_detSystem_map (d : ℤ) (X : ModuliSimplex α β) (e : ℤ) :
    {T : (detSystem K d α β).obj (op X) e →ₗ[K] _ | ∃ f : X ⟶ X,
      ((detSystem K d α β).map f.op e).hom = T}.Finite := by
  refine (Set.toFinite {LinearMap.id, -LinearMap.id}).subset ?_
  rintro _ ⟨f, rfl⟩
  have h (i) (hi : i < 2) := (LinearEquiv.ofBijective _
    ((ModuliSimplex.isLineIso_total f).1 i hi)).isUnit_det'
  obtain ⟨ε, hε⟩ := h 0 two_pos
  obtain ⟨ε', hε'⟩ := h 1 one_lt_two
  have h1 := ModuliSimplex.map_eq_smul K d f hε.symm hε'.symm e
  rcases Int.units_eq_one_or ((ε * ε') ^ d) with h0 | h0
  · exact .inl (LinearMap.ext fun s => (h1 s).trans (by rw [h0]; exact one_smul ℤ s))
  · exact .inr (LinearMap.ext fun s => (h1 s).trans (by rw [h0]; exact neg_one_smul ℤ s))

end Determinants

end StatementNotions.OpenModuli
