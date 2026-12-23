import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicConstant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RootSystem
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# The roots of unity are locally constant

If `n` is invertible in the base field, the sheaf of the `n`-th roots of unity is locally constant
and compatible with inverse images. If `n = a * b`, then the `a`-th roots of unity are the quotient
of the `n`-th ones by the powers with the exponent `a`.
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {n : ℕ} [NeZero n] {p q : LisseEtale S F}

/-- Over a field with all `n`-th roots of unity, they are constant near every point. -/
theorem exists_isEtale_restrict_eq {L : Type} [Field L] (hL : (primitiveRoots n L).Nonempty)
    (ι : L →+* p.ring) (s : Additive (rootsOfUnity n p.ring)) (P : PrimeSpectrum p.ring) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (rootSheaf S F n).obj.map f.op s = (rootSheaf S F n).obj.map f.op
          ((restrictRootsOfUnity ι n).toAdditive (rootsOfUnity.toFunction hL ι s P)) := by
  obtain ⟨q, f, hf, hP, h⟩ := exists_isEtale_const (rootsOfUnity.toFunction hL ι s) P
  let g := f.algHom.toRingHom
  refine ⟨q, f, hf, hP, (rootsOfUnity.bijective_toFunction hL (g.comp ι)).1
    (LocallyConstant.ext fun T ↦ ?_)⟩
  refine (rootsOfUnity.toFunction_restrict hL ι g s T).trans ((h T).trans ?_)
  exact ((rootsOfUnity.toFunction_restrict hL ι g _ T).trans
    (rootsOfUnity.toFunction_restrict_apply hL ι _ _)).symm

variable [NeZero (n : k)]

/-- A root of unity is trivial near a point, if it is one at the point. -/
theorem vanishesAt_rootSheaf_iff (s : Additive (rootsOfUnity n p.ring)) (P : PrimeSpectrum p.ring) :
    VanishesAt (rootSheaf S F n) s P ↔ ((s.toMul : p.ringˣ) : p.ring) - 1 ∈ P.asIdeal := by
  constructor
  · rintro ⟨q, f, -, ⟨Q, rfl⟩, h⟩
    have h' : f.algHom ((s.toMul : p.ringˣ) : p.ring) = 1 :=
      congrArg (fun u : Additive (rootsOfUnity n q.ring) ↦ ((u.toMul : q.ringˣ) : q.ring)) h
    change f.algHom _ ∈ Q.asIdeal
    rw [map_sub, h', map_one, sub_self]
    exact zero_mem _
  · intro h
    obtain ⟨q, f, L, _, hf, hf', hL, ⟨ι⟩⟩ := exists_isEtale_primitiveRoots n p
    obtain ⟨Q, rfl⟩ := hf' P
    let s' : Additive (rootsOfUnity n q.ring) := (rootSheaf S F n).obj.map f.op s
    obtain ⟨r, g, hg, hQ, hr⟩ := exists_isEtale_restrict_eq hL ι s' Q
    have h₀ : rootsOfUnity.toFunction hL ι s' Q = 0 := by
      refine (rootsOfUnity.toFunction_apply_eq_iff hL ι).2 ?_
      have h' : f.algHom (((s.toMul : p.ringˣ) : p.ring) - 1) ∈ Q.asIdeal := h
      rw [map_sub, map_one, ← map_one ι] at h'
      exact h'
    obtain ⟨T, rfl⟩ := hQ
    refine ⟨r, g ≫ f, hg.comp hf, ⟨T, rfl⟩, ?_⟩
    rw [h₀, map_zero] at hr
    exact (congr($((rootSheaf S F n).obj.map_comp f.op g.op) s)).trans (hr.trans (map_zero _))

theorem isLocallyConstantOn_rootSheaf (Z : Set (PrimeSpectrum p.ring)) :
    IsLocallyConstantOn (rootSheaf S F n) Z := fun P _ ↦ by
  obtain ⟨q, f, L, _, hf, hf', hL, ⟨ι⟩⟩ := exists_isEtale_primitiveRoots n p
  let φ := (restrictRootsOfUnity ι n).toAdditive.toIntLinearMap
  refine ⟨q, f, hf, hf' P, LinearMap.range φ, inferInstanceAs (Finite (Set.range φ)),
    fun r g _ t T _ ↦ ?_⟩
  let t' : Additive (rootsOfUnity n r.ring) := t
  have key (ξ : Additive (rootsOfUnity n L)) : VanishesAt (rootSheaf S F n)
      (t - (rootSheaf S F n).obj.map g.op (φ ξ)) T ↔
        rootsOfUnity.toFunction hL (g.algHom.toRingHom.comp ι) t' T = ξ :=
    (vanishesAt_rootSheaf_iff _ T).trans ((rootsOfUnity.sub_one_mem_iff (u := t')).trans
      (rootsOfUnity.toFunction_apply_eq_iff hL (g.algHom.toRingHom.comp ι)).symm)
  refine ⟨⟨φ _, _, rfl⟩, (key _).2 rfl, ?_⟩
  rintro ⟨_, ξ, rfl⟩ h
  exact Subtype.ext (congrArg φ ((key ξ).1 h).symm)

theorem isInverseImage_rootSheaf (f : p ⟶ q) : IsInverseImage (rootSheaf S F n) f :=
  fun p q _ _ f _ _ _ T ↦ by
  refine ⟨fun (t : Additive (rootsOfUnity n p.ring)) ↦ ?_,
    fun (s : Additive (rootsOfUnity n q.ring)) hs ↦ (vanishesAt_rootSheaf_iff s _).2 ?_⟩
  · obtain ⟨q', b, L, _, hb, hb', hL, ⟨ι⟩⟩ := exists_isEtale_primitiveRoots n q
    obtain ⟨Q, hQ⟩ := hb' (PrimeSpectrum.comap f.algHom.toRingHom T)
    obtain ⟨p', a, g, U, ha, h, rfl, -⟩ := hb.exists_pullback T Q hQ.symm
    let t' : Additive (rootsOfUnity n p'.ring) := (rootSheaf S F n).obj.map a.op t
    let ξ := rootsOfUnity.toFunction hL (g.algHom.toRingHom.comp ι) t' U
    obtain ⟨r, c, hc, ⟨W, hW⟩, hr⟩ :=
      exists_isEtale_restrict_eq hL (g.algHom.toRingHom.comp ι) t' U
    refine ⟨r, q', c ≫ a, b, c ≫ g, (restrictRootsOfUnity ι n).toAdditive ξ, hc.comp ha, hb,
      ⟨W, hW ▸ rfl⟩, by rw [Category.assoc, h, Category.assoc], ?_⟩
    exact (congr($((rootSheaf S F n).obj.map_comp a.op c.op) t)).trans hr
  · have h := (vanishesAt_rootSheaf_iff _ T).1 hs
    change f.algHom _ ∈ T.asIdeal
    rw [map_sub, map_one]
    exact h

/-- Near a point, a root of unity with trivial power is a power of a root of unity. -/
theorem exists_isEtale_nsmul_eq {a b : ℕ} (h : n = a * b) {s : Additive (rootsOfUnity n p.ring)}
    (hs : a • s = 0) (P : PrimeSpectrum p.ring) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∃ u : Additive (rootsOfUnity n q.ring), b • u = (rootSheaf S F n).obj.map f.op s := by
  obtain ⟨q, f, L, _, hf, hf', hL, ⟨ι⟩⟩ := exists_isEtale_primitiveRoots n p
  obtain ⟨Q, rfl⟩ := hf' P
  let s' : Additive (rootsOfUnity n q.ring) := (rootSheaf S F n).obj.map f.op s
  obtain ⟨η, hη⟩ := rootsOfUnity.exists_nsmul_eq hL h
    (ξ := rootsOfUnity.toFunction hL ι s' Q) (by
      have h₀ : a • s' = 0 := (map_nsmul ((rootSheaf S F n).obj.map f.op).hom a s).symm.trans
        ((congrArg _ hs).trans (map_zero _))
      refine congr($(map_nsmul (rootsOfUnity.toFunction hL ι) a s') _).symm.trans ?_
      rw [h₀, map_zero]
      rfl)
  obtain ⟨r, g, hg, ⟨T, hT⟩, hr⟩ := exists_isEtale_restrict_eq hL ι s' Q
  refine ⟨r, g ≫ f, hg.comp hf, ⟨T, hT ▸ rfl⟩,
    (restrictRootsOfUnity (g.algHom.toRingHom.comp ι) n).toAdditive η, ?_⟩
  rw [← map_nsmul, hη]
  exact (congr($((rootSheaf S F n).obj.map_comp f.op g.op) s).trans hr).symm

variable (S F) in
/-- The `a`-th roots of unity are a quotient of the `n`-th ones. -/
theorem exists_isColimit_rootPower {a b : ℕ} [NeZero a] (h : n = a * b) :
    ∃ w : (a • 𝟙 (rootSheaf S F n)) ≫ rootPower S F h = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ _ w)) := by
  have w : (a • 𝟙 (rootSheaf S F n)) ≫ rootPower S F h = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun (s : Additive (rootsOfUnity n p.unop.ring)) ↦
        Additive.toMul.injective (Subtype.ext ?_))))
    exact (pow_mul _ a b).symm.trans (h ▸ s.toMul.2)
  have : Epi (rootPower S F h) := epi_of_locally fun p (t : Additive (rootsOfUnity a p.ring)) ↦
    ⟨Presheaf.imageSieve (rootPower S F h).hom t, fun P ↦ by
      let t' : rootsOfUnity n p.ring := ⟨t.toMul, rootsOfUnity_le_of_dvd ⟨b, h⟩ t.toMul.2⟩
      obtain ⟨q, f, hf, hP, u, hu⟩ := exists_isEtale_nsmul_eq h (s := .ofMul t')
        (Additive.toMul.injective (Subtype.ext t.toMul.2)) P
      exact ⟨q, f, ⟨u, Additive.toMul.injective (Subtype.ext congr(($hu).toMul.1))⟩, hf, hP⟩,
        fun _ _ h ↦ h⟩
  have hE : (ShortComplex.mk _ _ w).Exact := exact_of_locally _ fun p s hs ↦
    ⟨Presheaf.imageSieve (a • 𝟙 (rootSheaf S F n) : rootSheaf S F n ⟶ _).hom s, fun P ↦ by
      obtain ⟨q, f, hf, hP, u, hu⟩ := exists_isEtale_nsmul_eq (h.trans (mul_comm a b)) (s := s)
        (Additive.toMul.injective (Subtype.ext congr(($hs).toMul.1))) P
      exact ⟨q, f, ⟨u, hu⟩, hf, hP⟩, fun _ _ h ↦ h⟩
  exact ⟨w, ⟨hE.gIsCokernel⟩⟩

end WebsterWilliamson.Weil
