import Canon.Lemmas.MainEquivalence.Covectors.Basic

/-!
# Covectors from split thickenings

A covector at a point is determined by its values on the points over square-zero extensions of the
algebra of the point, and every linear and natural choice of these values comes from a covector.
The reason is that every tangent vector is the composite of the universal first-order expansion
with an evaluation.

## Main definitions and results

* `DerivedGeometry.expansion`: the universal first-order expansion of a homomorphism.
* `DerivedGeometry.ClassicalPrestack.existsUnique_covector`: the covector with given values.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k R K : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing K] [Algebra k K]

/-- A homomorphism with a section whose kernel has square zero. -/
structure IsSplitThickening (p : R →ₐ[k] K) (i : K →ₐ[k] R) : Prop where
  section_apply (a : K) : p (i a) = a
  mul_eq_zero (a b : R) (ha : p a = 0) (hb : p b = 0) : a * b = 0

section FirstOrder

variable {M : Type u} [AddCommGroup M] [Module k M] [Module K M] [Module Kᵐᵒᵖ M]
  [IsCentralScalar K M] [IsScalarTower k K M]

/-- The homomorphism to a trivial square-zero extension of a derivation along a homomorphism. -/
def firstOrder (q : R →ₐ[k] K) (δ : R →ₗ[k] M)
    (h : ∀ a b, δ (a * b) = q a • δ b + q b • δ a) : R →ₐ[k] TrivSqZeroExt K M :=
  have h1 : δ 1 = 0 := by simpa using h 1 1
  { toFun := fun a => .inl (q a) + .inr (δ a)
    map_one' := by ext <;> simp [h1]
    map_mul' := fun a b => by ext <;> simp [h a b]
    map_zero' := by ext <;> simp
    map_add' := fun a b => by ext <;> simp
    commutes' := fun a => by
      have h2 : δ (algebraMap k R a) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
      ext <;> simp [h2, TrivSqZeroExt.algebraMap_eq_inl'] }

variable {q : R →ₐ[k] K} {δ : R →ₗ[k] M} (h : ∀ a b, δ (a * b) = q a • δ b + q b • δ a) (a : R)

@[simp]
theorem fst_firstOrder : (firstOrder q δ h a).fst = q a := by
  simp [firstOrder]

@[simp]
theorem snd_firstOrder : (firstOrder q δ h a).snd = δ a := by
  simp [firstOrder]

variable (k K M) in
/-- The tangent vectors of a trivial square-zero extension that belong to linear functionals. -/
def extensionVector : Module.Dual K M →ₗ[K] tangentVectors (TrivSqZeroExt.fstHom k K M) where
  toFun l :=
    ⟨{ toFun := fun a => l a.snd
       map_add' := fun a b => by simp
       map_smul' := fun c a => by simp [LinearMap.map_smul_of_tower] }, fun a b => by simp⟩
  map_add' l l' := by ext; simp
  map_smul' c l := by ext; simp

@[simp]
theorem extensionVector_apply (l : Module.Dual K M) (a : TrivSqZeroExt K M) :
    (extensionVector k K M l : TrivSqZeroExt K M →ₗ[k] K) a = l a.snd :=
  rfl

variable (k K M) in
theorem isSplitThickening_fstHom :
    IsSplitThickening (TrivSqZeroExt.fstHom k K M) (TrivSqZeroExt.inlAlgHom k K M) where
  section_apply a := by simp
  mul_eq_zero a b ha hb := by
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    ext <;> simp [ha', hb']

end FirstOrder

/-- The universal first-order expansion of a homomorphism. -/
def expansion (q : R →ₐ[k] K) :
    R →ₐ[k] TrivSqZeroExt K (Module.Dual K (tangentVectors q)) :=
  firstOrder q
    { toFun := fun a =>
        { toFun := fun D => (D : R →ₗ[k] K) a
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp } fun a b => LinearMap.ext fun D => D.2 a b

@[simp]
theorem fst_expansion (q : R →ₐ[k] K) (a : R) : (expansion q a).fst = q a :=
  fst_firstOrder _ a

theorem snd_expansion_apply (q : R →ₐ[k] K) (a : R) (D : tangentVectors q) :
    (expansion q a).snd D = (D : R →ₗ[k] K) a := by
  rw [expansion, snd_firstOrder]
  rfl

/-- The first-order expansion along one tangent vector. -/
def expansionAlong (q : R →ₐ[k] K) (D : tangentVectors q) : R →ₐ[k] DualNumber K :=
  firstOrder q D.1 D.2

@[simp]
theorem fst_expansionAlong (q : R →ₐ[k] K) (D : tangentVectors q) (a : R) :
    (expansionAlong q D a).fst = q a :=
  fst_firstOrder _ a

@[simp]
theorem snd_expansionAlong (q : R →ₐ[k] K) (D : tangentVectors q) (a : R) :
    (expansionAlong q D a).snd = (D : R →ₗ[k] K) a :=
  snd_firstOrder _ a

namespace ClassicalPrestack

variable {X : ClassicalPrestack k}

/-- Every point which maps to `x` has a first-order expansion at `x`. -/
theorem exists_expansion {w x : X.obj} (g : w ⟶ x) :
    ∃ (d : X.obj) (m : w ⟶ d) (p : d ⟶ x) (i : X.p.obj x →ₐ[k] X.p.obj d)
      (E : tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] tangentVectors (X.p.map p).hom),
      m ≫ p = g ∧ IsSplitThickening (X.p.map p).hom i ∧
        ∀ D, (∀ a, (E D : X.p.obj d →ₗ[k] X.p.obj x) (i a) = 0) ∧
          ∀ a, (E D : X.p.obj d →ₗ[k] X.p.obj x) ((X.p.map m).hom a) =
            (D : X.p.obj w →ₗ[k] X.p.obj x) a := by
  let q := (X.p.map g).hom
  let M := Module.Dual (X.p.obj x) (tangentVectors q)
  obtain ⟨d, m, e, hm⟩ := X.exists_lift_iso w (CommAlgCat.ofHom (expansion q))
  let ε : TrivSqZeroExt (X.p.obj x) M →ₐ[k] X.p.obj d := e.hom.hom
  let ε' : X.p.obj d →ₐ[k] TrivSqZeroExt (X.p.obj x) M := e.inv.hom
  have hε (a) : ε' (ε a) = a := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) a
  have hε' (a) : ε (ε' a) = a := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.inv_hom_id) a
  have hm' (a) : (X.p.map m).hom a = ε (expansion q a) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm) a
  obtain ⟨p, hp, hmp⟩ := X.exists_factor m g
    (CommAlgCat.ofHom ((TrivSqZeroExt.fstHom k (X.p.obj x) M).comp ε')) (by
      ext a
      show q a = (ε' ((X.p.map m).hom a)).fst
      rw [hm', hε]
      exact (fst_expansion q a).symm)
  have hp' (a) : (X.p.map p).hom a = (ε' a).fst :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hp) a
  refine ⟨d, m, p, ε.comp (TrivSqZeroExt.inlAlgHom k _ M),
    { toFun := fun D => ⟨(extensionVector k _ M (Module.Dual.eval _ _ D)).1 ∘ₗ ε'.toLinearMap,
        DerivedGeometry.comp_mem_tangentVectors ε' (extensionVector k _ M _).2 fun a =>
          (hp' a).symm⟩
      map_add' := fun D E => by
        ext a
        simp
      map_smul' := fun c D => by
        ext a
        simp }, hmp, ⟨fun a => ?_, fun a b ha hb => ?_⟩, fun D => ⟨fun a => ?_, fun a => ?_⟩⟩
  · rw [hp']
    simp [hε]
  · rw [hp'] at ha hb
    rw [← hε' a, ← hε' b, ← map_mul]
    have h : ε' a * ε' b = 0 := by ext <;> simp [ha, hb]
    rw [h, map_zero]
  · show (ε' (ε (.inl a))).snd D = 0
    rw [hε]
    rfl
  · show (ε' ((X.p.map m).hom a)).snd D = _
    rw [hm', hε]
    exact snd_expansion_apply q a D

/-- Covectors with equal values are equal. -/
theorem Covector.ext_apply {x : X.obj} {ξ ξ' : Covector x}
    (h : ∀ (w : X.obj) (g : w ⟶ x) D, ξ.toFun g D = ξ'.toFun g D) : ξ = ξ' := by
  obtain ⟨f, _⟩ := ξ
  obtain ⟨f', _⟩ := ξ'
  obtain rfl : f = f' := funext fun w => funext fun g => LinearMap.ext (h w g)
  rfl

/-- The value of a covector on a tangent vector that comes from another point. -/
theorem Covector.toFun_eq {w d x : X.obj} (ξ : Covector x) {m : w ⟶ d} {p : d ⟶ x} {g : w ⟶ x}
    (h : m ≫ p = g) {D : tangentVectors (X.p.map g).hom} {D' : tangentVectors (X.p.map p).hom}
    (hD : ∀ a, (D : X.p.obj w →ₗ[k] X.p.obj x) a =
      (D' : X.p.obj d →ₗ[k] X.p.obj x) ((X.p.map m).hom a)) : ξ.toFun g D = ξ.toFun p D' := by
  subst h
  exact (congrArg _ (Subtype.ext (LinearMap.ext hD))).trans (ξ.map_comp m p D')

/-- A choice of linear functionals on the vertical tangent vectors of the split thickenings of a
point is natural if it is compatible with maps of thickenings. -/
def IsNaturalForm {x : X.obj} (val : ∀ ⦃d : X.obj⦄ (p : d ⟶ x), (X.p.obj x →ₐ[k] X.p.obj d) →
    tangentVectors (X.p.map p).hom →ₗ[X.p.obj x] X.p.obj x) : Prop :=
  ∀ ⦃d d' : X.obj⦄ (u : d ⟶ d') (p : d ⟶ x) (p' : d' ⟶ x) (i : X.p.obj x →ₐ[k] X.p.obj d)
    (i' : X.p.obj x →ₐ[k] X.p.obj d') (D : tangentVectors (X.p.map p).hom)
    (D' : tangentVectors (X.p.map p').hom), u ≫ p' = p → IsSplitThickening (X.p.map p).hom i →
    IsSplitThickening (X.p.map p').hom i' → (∀ a, (X.p.map u).hom (i a) = i' a) →
    (∀ a, (D : X.p.obj d →ₗ[k] X.p.obj x) a =
      (D' : X.p.obj d' →ₗ[k] X.p.obj x) ((X.p.map u).hom a)) →
    (∀ a, (D' : X.p.obj d' →ₗ[k] X.p.obj x) (i' a) = 0) → val p i D = val p' i' D'

section

variable {x : X.obj} {val : ∀ ⦃d : X.obj⦄ (p : d ⟶ x), (X.p.obj x →ₐ[k] X.p.obj d) →
    tangentVectors (X.p.map p).hom →ₗ[X.p.obj x] X.p.obj x} (hval : IsNaturalForm val)

include hval in
/-- The value of a natural form depends on the tangent vector only. -/
theorem IsNaturalForm.eq {w d d' : X.obj} {m : w ⟶ d} {m' : w ⟶ d'} {p : d ⟶ x} {p' : d' ⟶ x}
    (hm : m ≫ p = m' ≫ p') {i : X.p.obj x →ₐ[k] X.p.obj d} {i' : X.p.obj x →ₐ[k] X.p.obj d'}
    (hi : IsSplitThickening (X.p.map p).hom i) (hi' : IsSplitThickening (X.p.map p').hom i')
    {D : tangentVectors (X.p.map p).hom} {D' : tangentVectors (X.p.map p').hom}
    (hD : ∀ a, (D : X.p.obj d →ₗ[k] X.p.obj x) (i a) = 0)
    (hD' : ∀ a, (D' : X.p.obj d' →ₗ[k] X.p.obj x) (i' a) = 0)
    (h : ∀ a, (D : X.p.obj d →ₗ[k] X.p.obj x) ((X.p.map m).hom a) =
      (D' : X.p.obj d' →ₗ[k] X.p.obj x) ((X.p.map m').hom a)) : val p i D = val p' i' D' := by
  obtain ⟨d₁, u, e, hu⟩ := X.exists_lift_iso d (CommAlgCat.ofHom (expansionAlong _ D))
  let ε : DualNumber (X.p.obj x) →ₐ[k] X.p.obj d₁ := e.hom.hom
  let ε' : X.p.obj d₁ →ₐ[k] DualNumber (X.p.obj x) := e.inv.hom
  have hε (a) : ε' (ε a) = a := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) a
  have hε' (a) : ε (ε' a) = a := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.inv_hom_id) a
  have hu' (a) : (X.p.map u).hom a = ε (expansionAlong _ D a) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hu) a
  have hmp (a) : (X.p.map p).hom ((X.p.map m).hom a) = (X.p.map p').hom ((X.p.map m').hom a) := by
    have h := congrArg (fun n => (X.p.map n).hom a) hm
    simpa [Functor.map_comp] using h
  -- the point over the dual numbers
  obtain ⟨p₁, hp₁, hup⟩ := X.exists_factor u p
    (CommAlgCat.ofHom ((TrivSqZeroExt.fstHom k (X.p.obj x) (X.p.obj x)).comp ε')) (by
      ext a
      show (X.p.map p).hom a = (ε' ((X.p.map u).hom a)).fst
      rw [hu', hε]
      simp)
  obtain ⟨v, hv, hmv⟩ := X.exists_factor m' (m ≫ u)
    (CommAlgCat.ofHom (ε.comp (expansionAlong _ D'))) (by
      ext a
      rw [Functor.map_comp]
      show (X.p.map u).hom ((X.p.map m).hom a) = ε (expansionAlong _ D' ((X.p.map m').hom a))
      rw [hu']
      refine congrArg ε (TrivSqZeroExt.ext ?_ ?_)
      · simpa using hmp a
      · simpa using h a)
  have hp₁' (a) : (X.p.map p₁).hom a = (ε' a).fst :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hp₁) a
  have hv' (a) : (X.p.map v).hom a = ε (expansionAlong _ D' a) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hv) a
  have hvp : v ≫ p₁ = p' := X.hom_ext_of_factor m' (by
    ext a
    rw [Functor.map_comp]
    show (X.p.map p₁).hom ((X.p.map v).hom a) = _
    rw [hp₁', hv', hε]
    simp) (by rw [reassoc_of% hmv, hup, hm])
  let i₁ : X.p.obj x →ₐ[k] X.p.obj d₁ := ε.comp (TrivSqZeroExt.inlAlgHom k _ _)
  have hi₁ : IsSplitThickening (X.p.map p₁).hom i₁ := by
    refine ⟨fun a => ?_, fun a b ha hb => ?_⟩
    · rw [hp₁']
      simp [i₁, hε]
    · rw [hp₁'] at ha hb
      rw [← hε' a, ← hε' b, ← map_mul]
      have h : ε' a * ε' b = 0 := by ext <;> simp [ha, hb]
      rw [h, map_zero]
  let D₁ : tangentVectors (X.p.map p₁).hom :=
    ⟨{ toFun := fun a => (ε' a).snd
       map_add' := fun a b => by simp
       map_smul' := fun c a => by simp }, fun a b => by simp [hp₁', mul_comm]⟩
  have hD₁ (a) : (D₁ : X.p.obj d₁ →ₗ[k] X.p.obj x) (i₁ a) = 0 := by
    show (ε' (ε (.inl a))).snd = 0
    rw [hε]
    simp
  rw [hval u p p₁ i i₁ D D₁ hup hi hi₁ (fun a => ?_) (fun a => ?_) hD₁,
    hval v p' p₁ i' i₁ D' D₁ hvp hi' hi₁ (fun a => ?_) (fun a => ?_) hD₁]
  · rw [hv']
    exact congrArg ε (TrivSqZeroExt.ext (by simp [hi'.section_apply])
      (by simp [hD']))
  · show _ = (ε' ((X.p.map v).hom a)).snd
    rw [hv', hε]
    simp
  · rw [hu']
    exact congrArg ε (TrivSqZeroExt.ext (by simp [hi.section_apply])
      (by simp [hD]))
  · show _ = (ε' ((X.p.map u).hom a)).snd
    rw [hu', hε]
    simp

include hval in
/-- **A covector is the same as a natural form on the split thickenings.** -/
theorem IsNaturalForm.existsUnique_covector : ∃! ξ : Covector x, ∀ ⦃d : X.obj⦄ (p : d ⟶ x)
    (i : X.p.obj x →ₐ[k] X.p.obj d) (D : tangentVectors (X.p.map p).hom),
    IsSplitThickening (X.p.map p).hom i → (∀ a, (D : X.p.obj d →ₗ[k] X.p.obj x) (i a) = 0) →
      ξ.toFun p D = val p i D := by
  choose d m p i E hmp hi hE using fun (w : X.obj) (g : w ⟶ x) => exists_expansion g
  refine ⟨⟨fun w g => (val (p w g) (i w g)).comp (E w g), fun w w' n g D => ?_⟩,
    fun d' p' i' D hi' hD => ?_, fun ξ hξ => ?_⟩
  · refine hval.eq (m := m _ _) (m' := n ≫ m _ _) (by rw [hmp, Category.assoc, hmp])
      (hi _ _) (hi _ _) (hE _ _ _).1 (hE _ _ _).1 fun a => ?_
    refine ((hE _ _ _).2 a).trans (((hE _ g D).2 ((X.p.map n).hom a)).symm.trans ?_)
    exact congrArg (fun f => (E w' g D : X.p.obj (d w' g) →ₗ[k] X.p.obj x) (f.hom a))
      (X.p.map_comp n (m w' g)).symm
  · refine hval.eq (m := m _ _) (m' := 𝟙 _) (by rw [hmp, Category.id_comp]) (hi _ _) hi'
      (hE _ _ _).1 hD fun a => ?_
    rw [(hE _ _ _).2, X.p.map_id]
    rfl
  · refine Covector.ext_apply fun w g D => ?_
    exact (ξ.toFun_eq (hmp w g) fun a => ((hE w g D).2 a).symm).trans
      (hξ (p w g) (i w g) (E w g D) (hi w g) (hE w g D).1)

end

/-- **A covector from functionals that exist on the split thickenings**, with a property that makes
them compatible. -/
theorem existsUnique_covector {x : X.obj} (r : ∀ ⦃d : X.obj⦄ (p : d ⟶ x),
      (X.p.obj x →ₐ[k] X.p.obj d) → (tangentVectors (X.p.map p).hom →ₗ[X.p.obj x] X.p.obj x) → Prop)
    (hex : ∀ ⦃d : X.obj⦄ (p : d ⟶ x) (i : X.p.obj x →ₐ[k] X.p.obj d),
      IsSplitThickening (X.p.map p).hom i → ∃ f, r p i f)
    (hr : ∀ ⦃d d' : X.obj⦄ (u : d ⟶ d') (p : d ⟶ x) (p' : d' ⟶ x) (i : X.p.obj x →ₐ[k] X.p.obj d)
      (i' : X.p.obj x →ₐ[k] X.p.obj d') (f f') (D : tangentVectors (X.p.map p).hom)
      (D' : tangentVectors (X.p.map p').hom), u ≫ p' = p → IsSplitThickening (X.p.map p).hom i →
      IsSplitThickening (X.p.map p').hom i' → (∀ a, (X.p.map u).hom (i a) = i' a) →
      (∀ a, (D : X.p.obj d →ₗ[k] X.p.obj x) a =
        (D' : X.p.obj d' →ₗ[k] X.p.obj x) ((X.p.map u).hom a)) →
      (∀ a, (D' : X.p.obj d' →ₗ[k] X.p.obj x) (i' a) = 0) → r p i f → r p' i' f' → f D = f' D') :
    ∃! ξ : Covector x, ∀ ⦃d : X.obj⦄ (p : d ⟶ x) (i : X.p.obj x →ₐ[k] X.p.obj d) (f)
      (D : tangentVectors (X.p.map p).hom), IsSplitThickening (X.p.map p).hom i → r p i f →
        (∀ a, (D : X.p.obj d →ₗ[k] X.p.obj x) (i a) = 0) → ξ.toFun p D = f D := by
  classical
  have h (d : X.obj) (p : d ⟶ x) (i : X.p.obj x →ₐ[k] X.p.obj d) :
      ∃ f, IsSplitThickening (X.p.map p).hom i → r p i f := by
    by_cases hi : IsSplitThickening (X.p.map p).hom i
    · exact (hex p i hi).imp fun _ hf _ => hf
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose val hval using h
  have hn : IsNaturalForm val := fun d d' u p p' i i' D D' hu hi hi' hii hD hD' =>
    hr u p p' i i' _ _ D D' hu hi hi' hii hD hD' (hval _ _ _ hi) (hval _ _ _ hi')
  have hD₀ {d : X.obj} {p : d ⟶ x} (D : tangentVectors (X.p.map p).hom) (a) :
      (D : X.p.obj d →ₗ[k] X.p.obj x) a =
        (D : X.p.obj d →ₗ[k] X.p.obj x) ((X.p.map (𝟙 d)).hom a) := by
    rw [X.p.map_id]
    rfl
  refine (existsUnique_congr fun ξ => ⟨fun h d p i f D hi hf hD => ?_, fun h d p i D hi hD =>
    h p i _ D hi (hval _ _ _ hi) hD⟩).1 hn.existsUnique_covector
  exact (h p i D hi hD).trans (hr (𝟙 d) p p i i _ _ D D (Category.id_comp p) hi hi
    (fun a => by rw [X.p.map_id]; rfl) (hD₀ D) hD (hval _ _ _ hi) hf)

end ClassicalPrestack

end DerivedGeometry

end
