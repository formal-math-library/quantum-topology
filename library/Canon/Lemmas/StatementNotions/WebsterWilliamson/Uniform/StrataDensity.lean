import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Torsion
import Mathlib.RingTheory.Smooth.Flat

/-!
# Locally constant sheaves on the strata of a closed braid

Every stratum of the space of a closed braid has a generic point. So a section of a sheaf that is
locally constant on the strata vanishes, if it vanishes on an open part that meets every stratum.

## Main results

* `WebsterWilliamson.braidStack.exists_generic`: the generic points.
* `WebsterWilliamson.eq_zero_of_strata`: maps to a sheaf that is locally constant on the strata.
-/

open CategoryTheory Opposite TensorProduct

namespace WebsterWilliamson

open QuotientStack LisseEtale

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p : LisseEtale S F}

/-- A section of a sheaf that is locally constant on `D` vanishes at a point `T` in `D`, if on every
étale neighbourhood it vanishes at a point of `D` that specialises to `T`. -/
theorem vanishesAt_of_isLocallyConstantOn {D : Set (PrimeSpectrum p.ring)}
    (hL : Weil.IsLocallyConstantOn L D) {t : L.obj.obj (op p)} {T : PrimeSpectrum p.ring}
    (hT : T ∈ D) (h : ∀ {q : LisseEtale S F} (g : q ⟶ p), IsEtale g → ∀ T',
      Weil.spectrumMap g T' = T → ∃ T₁ ≤ T', Weil.spectrumMap g T₁ ∈ D ∧
        Weil.VanishesAt L (L.obj.map g.op t) T₁) : Weil.VanishesAt L t T := by
  obtain ⟨q, g, hg, ⟨T', rfl⟩, V, -, hV⟩ := hL T hT
  refine Weil.vanishesAt_of_map hg ?_
  have hid (T₁ : PrimeSpectrum q.ring) (h : Weil.spectrumMap g T₁ ∈ D) :
      T₁.comap (𝟙 q ≫ g).algHom.toRingHom ∈ D := by rwa [Category.id_comp]
  obtain ⟨v, hv, -⟩ := hV q (𝟙 q) .id (L.obj.map g.op t) T' (hid _ hT)
  obtain ⟨T₁, hT₁, hD, h₁⟩ := h g hg T' rfl
  have h₂ := (isOpen_setOf_vanishesAt _).stableUnderGeneralization
    ((PrimeSpectrum.le_iff_specializes _ _).1 hT₁) hv
  have h₃ := (Weil.vanishing L T₁).sub_mem h₂ h₁
  rw [sub_right_comm, sub_self] at h₃
  have h₄ : v = 0 := (hV q (𝟙 q) .id 0 T₁ (hid _ hD)).unique h₃ (by
    rw [ZeroMemClass.coe_zero, map_zero, sub_zero]
    exact (Weil.vanishing L T₁).zero_mem)
  simpa [h₄] using hv

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]
  {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {A : Type} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] {x : S.Points A}

/-- A map from a sheaf that is compatible with inverse images is zero, if it is zero on the schemes
that are étale over an atlas. -/
theorem QuotientStack.IsAtlas.eq_zero (hx : IsAtlas x) (hK : IsCartesian S F R K) {f : K ⟶ L}
    (h : ∀ {q : LisseEtale S F} (g : q ⟶ hx.1.scheme F), IsEtale g → ∀ s : K.obj.obj (op q),
      f.hom.app (op q) s = 0) : f = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
  obtain ⟨g⟩ := hx.nonempty_lisseHom p.unop
  refine Weil.eq_zero_of_vanishesAt fun T ↦ ?_
  obtain ⟨p', q', a, b, g', s', ha, hb, hT, -, e⟩ := ((hK g).sections T).1 s
  refine ⟨p', a, ha, hT, ?_⟩
  have h₁ {q r : LisseEtale S F} (c : q ⟶ r) (t : K.obj.obj (op r)) :
      L.obj.map c.op (f.hom.app (op r) t) = f.hom.app (op q) (K.obj.map c.op t) :=
    congr($(f.hom.naturality c.op) t).symm
  exact (h₁ a s).trans ((congrArg (f.hom.app (op p')) e).trans ((h₁ g' s').symm.trans (by
    rw [h b hb, map_zero])))

end

namespace braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

variable (w k) in
/-- Every stratum of the space of a closed braid has a generic point. It specialises to all points
where the entries below the diagonal vanish for the crossings of the stratum. -/
theorem exists_generic (J : Finset (Fin w.length)) : ∃ P : PrimeSpectrum (CoordinateRing w k),
    (∀ a, entry a (universalPoint w k) ∈ P.asIdeal ↔ a ∈ J) ∧
      ∀ Q : PrimeSpectrum (CoordinateRing w k),
        (∀ a ∈ J, entry a (universalPoint w k) ∈ Q.asIdeal) → P ≤ Q := by
  classical
  obtain ⟨v, hv, hdet⟩ := exists_eval (k := k) J
  let T : Set (Place w) := entryPlace '' (J : Set (Fin w.length))
  obtain ⟨P, hP⟩ := exists_primeSpectrum_specialise (CoordinateRing w k) hdet T
  have hT {a : Fin w.length} : entryPlace a ∈ T ↔ a ∈ J :=
    (injective_entryPlace.mem_set_image).trans Finset.mem_coe
  refine ⟨P, fun a ↦ ?_, fun Q hQ c hc ↦ ?_⟩
  · rw [entry_universalPoint]
    refine (hP _).trans ?_
    rw [specialise_X]
    split_ifs with h
    · rw [MvPolynomial.C_eq_zero, hv a]
    · exact iff_of_false (MvPolynomial.X_ne_zero _) (mt hT.2 h)
  · obtain ⟨⟨f, u⟩, h⟩ := IsLocalization.surj (Submonoid.powers (determinant w k)) c
    have hu := IsLocalization.map_units (CoordinateRing w k) u
    rw [← Ideal.mul_unit_mem_iff_mem _ hu, h] at hc ⊢
    let r : MvPolynomial (Place w) k →+* CoordinateRing w k ⧸ Q.asIdeal :=
      (Ideal.Quotient.mk _).comp (algebraMap _ _)
    have hr : r.comp (specialise v T).toRingHom = r := by
      refine MvPolynomial.ringHom_ext (fun b ↦ ?_) fun i ↦ ?_
      · exact congrArg r ((specialise v T).commutes b)
      · change r (specialise v T (.X i)) = r (.X i)
        rw [specialise_X]
        split_ifs with hi
        · obtain ⟨a, ha, rfl⟩ := hi
          rw [(hv a).2 ha, map_zero, map_zero]
          refine (Ideal.Quotient.eq_zero_iff_mem.2 ?_).symm
          have := hQ a ha
          rwa [entry_universalPoint] at this
        · rfl
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    change r f = 0
    rw [← hr]
    exact (congrArg r ((hP f).1 hc)).trans (map_zero r)

variable {F : Type} [Field F] [Algebra k F]

/-- Let an open part meet the stratum of `J`. In a scheme that is étale over the space, every point
where the entries below the diagonal vanish for the crossings in `J` is the specialisation of a
point that lies in the stratum and in the open part. -/
theorem exists_mem_openPart [Fintype k] [IsAlgClosure k F] {J : Finset (Fin w.length)}
    {U : OpenPart (braidStack w k)} {x : (braidStack w k).Points F} (hx : x ∈ U.1 F)
    (hxJ : ∀ a, entry a x = 0 ↔ a ∈ J) {q : LisseEtale (braidStack w k) F}
    {g : q ⟶ (isAtlas_universalPoint w k).1.scheme F} (hg : IsEtale g) {T : PrimeSpectrum q.ring}
    (hT : ∀ a ∈ J, entry a q.point ∈ T.asIdeal) :
    ∃ T₁ ≤ T, (∀ a, entry a q.point ∈ T₁.asIdeal ↔ a ∈ J) ∧
      ∃ (r : LisseEtale (braidStack w k) F) (h : r ⟶ q), IsEtale h ∧
        T₁ ∈ Set.range (Weil.spectrumMap h) ∧ r.point ∈ U.1 r.ring := by
  let C := CoordinateRing w k
  let φ : C →ₐ[k] q.ring := g.algHom.comp Algebra.TensorProduct.includeRight
  have hφ : QuotientStack.mapPoint φ (universalPoint w k) = g.translation • q.point :=
    (mapPoint_comp ..).trans g.translation_smul.symm
  have he (a) : φ (entry a (universalPoint w k)) = entryUnit a g.translation * entry a q.point := by
    rw [← entry_smul, ← hφ, entry_mapPoint]
  have hflat : φ.toRingHom.Flat := by
    let : Algebra (F ⊗[k] C) q.ring := g.algHom.toRingHom.toAlgebra
    have : Algebra.Etale (F ⊗[k] C) q.ring := hg
    have h₁ : g.algHom.toRingHom.Flat := Algebra.Smooth.flat (F ⊗[k] C) q.ring
    have h₂ : (Algebra.TensorProduct.includeLeft : C →ₐ[C] C ⊗[k] F).toRingHom.Flat :=
      RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat C (C ⊗[k] F)))
    exact (h₂.comp (.of_bijective (Algebra.TensorProduct.comm k C F).bijective)).comp h₁
  obtain ⟨P, hP, hP'⟩ := exists_generic w k J
  have hmem (T' : PrimeSpectrum q.ring) (a) : entry a q.point ∈ T'.asIdeal ↔
      entry a (universalPoint w k) ∈ (T'.comap φ.toRingHom).asIdeal := by
    change _ ↔ φ (entry a (universalPoint w k)) ∈ T'.asIdeal
    rw [he, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)]
  obtain ⟨T₁, hT₁, rfl⟩ := hflat.generalizingMap_comap ((PrimeSpectrum.le_iff_specializes _ _).1
    (hP' (T.comap φ.toRingHom) fun a ha ↦ (hmem T a).1 (hT a ha)))
  refine ⟨T₁, (PrimeSpectrum.le_iff_specializes _ _).2 hT₁, fun a ↦ (hmem T₁ a).trans (hP a), ?_⟩
  obtain ⟨I, hI⟩ := U.2 C (universalPoint w k)
  obtain ⟨e, rfl, -⟩ := existsUnique_mapPoint x
  obtain ⟨c, hc, hc₀⟩ : ∃ c ∈ I, e c ≠ 0 := by
    by_contra! h
    have h' := (hI F e).1 hx
    rw [(Ideal.map_eq_bot_iff_le_ker (I := I) e).2 h] at h'
    exact bot_ne_top h'
  have hcT : φ c ∉ T₁.asIdeal := fun h ↦ hc₀ (hP' ⟨RingHom.ker e, RingHom.ker_isPrime _⟩
    (fun a ha ↦ (hxJ a).2 ha) h)
  have : Algebra.Etale q.ring (Localization.Away (φ c)) := .of_isLocalizationAway (φ c)
  obtain ⟨T₂, hT₂⟩ := (PrimeSpectrum.localization_away_comap_range
    (Localization.Away (φ c)) (φ c)).ge (show T₁ ∈ PrimeSpectrum.basicOpen (φ c) from hcT)
  refine ⟨_, q.ofEtaleMap (Localization.Away (φ c)), q.isEtale_ofEtaleMap _, ⟨T₂, hT₂⟩, ?_⟩
  let ψ := (q.ofEtaleMap (Localization.Away (φ c))).algHom
  refine (SubMulAction.smul_mem_iff' _ (g := mapGroup ψ g.translation)).1 ?_
  have h : QuotientStack.mapPoint (ψ.comp φ) (universalPoint w k) =
      mapGroup ψ g.translation • QuotientStack.mapPoint ψ q.point := by
    rw [mapPoint_comp, hφ, mapPoint_smul]
  exact h ▸ (hI _ _).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (ψ.comp φ) hc)
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (φ c)) (φ c)))

theorem mem_asIdeal_iff [Algebra.IsSeparable k F] {p q : LisseEtale (braidStack w k) F} (f : p ⟶ q)
    (T : PrimeSpectrum p.ring) (a : Fin w.length) :
    entry a q.point ∈ (Weil.spectrumMap f T).asIdeal ↔ entry a p.point ∈ T.asIdeal := by
  have h : f.algHom (entry a q.point) = entryUnit a f.translation * entry a p.point := by
    rw [← entry_smul, f.translation_smul, entry_mapPoint]
  change f.algHom (entry a q.point) ∈ T.asIdeal ↔ _
  rw [h, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)]

/-- Let the sheaf `L` be locally constant on the strata of the space of a closed braid. If the sheaf
`K` vanishes on an open part that meets every stratum, then there is no map from `K` to `L` except
zero. -/
theorem eq_zero_of_strata [Fintype k] [IsAlgClosure k F] {R : Type} [CommRing R]
    {K L : Sheaf (lisseEtaleTopology (braidStack w k) F) (ModuleCat.{0} R)}
    (hK : IsCartesian _ F R K) {U : OpenPart (braidStack w k)}
    (hKU : ∀ p : LisseEtale (braidStack w k) F, p.point ∈ U.1 p.ring →
      Subsingleton (K.obj.obj (op p)))
    (hL : ∀ (p : LisseEtale (braidStack w k) F) (J : Finset (Fin w.length)),
      Weil.IsLocallyConstantOn L {P | ∀ a, entry a p.point ∈ P.asIdeal ↔ a ∈ J})
    (hU : ∀ J : Finset (Fin w.length), ∃ x ∈ U.1 F, ∀ a, entry a x = 0 ↔ a ∈ J) (f : K ⟶ L) :
    f = 0 := by
  classical
  refine (isAtlas_universalPoint w k).eq_zero hK fun {q} g hg s ↦
    Weil.eq_zero_of_vanishesAt fun T ↦ ?_
  let J := Finset.univ.filter fun a ↦ entry a q.point ∈ T.asIdeal
  have hJ (a) : entry a q.point ∈ T.asIdeal ↔ a ∈ J := by simp [J]
  obtain ⟨x, hx, hxJ⟩ := hU J
  refine vanishesAt_of_isLocallyConstantOn (hL q J) hJ fun {r} b hb T' hT' ↦ ?_
  obtain rfl := hT'
  obtain ⟨T₁, h₁, h₂, r', h, hh, hT₁, hr⟩ := exists_mem_openPart hx hxJ (hb.comp hg) (T := T')
    fun a ha ↦ (mem_asIdeal_iff b T' a).1 ((hJ a).2 ha)
  refine ⟨T₁, h₁, fun a ↦ (mem_asIdeal_iff b T₁ a).trans (h₂ a), r', h, hh, hT₁, ?_⟩
  have := hKU r' hr
  have h₃ : L.obj.map h.op (L.obj.map b.op (f.hom.app (op q) s)) =
      f.hom.app (op r') (K.obj.map (h ≫ b).op s) :=
    (congr($(L.obj.map_comp b.op h.op) _)).symm.trans
      (congr($(f.hom.naturality (h ≫ b).op) s)).symm
  rw [h₃, Subsingleton.elim (K.obj.map (h ≫ b).op s) 0, map_zero]

end braidStack

end WebsterWilliamson
