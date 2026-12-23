import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LineSum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ThomQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.AffineBundle
import Mathlib.Data.Matrix.Mul

/-!
# Classes on the zero section of a sum of line bundles

The inverse image of a sheaf to a sum of line bundles has a quotient that is supported on the zero
section. If the products with the Chern classes of the line bundles are injective, then the classes
of the quotient are the multiples of the product of the Chern classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.nonzeroCharts`: the charts off the zero section.
* `WebsterWilliamson.QuotientStack.ChernClasses.multiples`: the multiples of a product of Chern
  classes.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.exists_thomQuotient`: the classes of the quotient.
-/

universe w

open CategoryTheory Limits Abelian Matrix StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace lineSum

/-- The charts of a sum of line bundles where the coordinates have no common zero. -/
def nonzeroCharts {n : ℕ} (χ : Fin n → Character S) : ObjectProperty (Chart (lineSum χ) F) :=
  fun q ↦ ∃ w : Fin n → q.ring, w ⬝ᵥ q.point.2 = 1

variable {F}

theorem nonzeroCharts_of_hom {n : ℕ} {χ : Fin n → Character S}
    ⦃p q : Chart (lineSum χ) F⦄ (f : p ⟶ q) (h : nonzeroCharts F χ q) : nonzeroCharts F χ p := by
  obtain ⟨w, hw⟩ := h
  let g : S.Group p.ring := f.translation
  let v : Fin n → q.ring := q.point.2
  let v' : Fin n → p.ring := p.point.2
  have hv (i : Fin n) : (χ i).value _ g * v' i = f.algHom (v i) :=
    congrFun congr(($f.translation_smul).2) i
  refine ⟨fun i ↦ f.algHom (w i) * (χ i).value _ g, ?_⟩
  have hw : ∑ i, w i * v i = 1 := hw
  change ∑ i, f.algHom (w i) * (χ i).value _ g * v' i = 1
  simp_rw [mul_assoc, hv, ← map_mul, ← map_sum, hw, map_one]

variable {n : ℕ} (χ : Fin (n + 1) → Character S) {q : Chart (lineSum χ) F}

/-- The coordinates have no common zero where the last one is invertible. -/
theorem nonzeroCharts_of_imagePart (h : imagePart F (unitPart χ) q) : nonzeroCharts F χ q := by
  obtain ⟨x, hx⟩ := (imagePart_iff_of_bijective fun _ _ _ ↦ Function.bijective_id).1 h
  obtain ⟨u, hu⟩ := mem_range_unitPart_iff.1 ⟨x, hx⟩
  refine ⟨Pi.single (Fin.last n) u⁻¹.1, ?_⟩
  rw [single_dotProduct]
  exact (congrArg _ hu.symm).trans u.inv_mul

/-- The coordinates have no common zero where those but the last one have none. -/
theorem nonzeroCharts_of_restrict (h : nonzeroCharts F (χ ∘ Fin.castSucc)
    ((chartMap (isAffineBundle_restrict χ).isSmooth).obj q)) : nonzeroCharts F χ q := by
  obtain ⟨w, hw⟩ := h
  let w : Fin n → q.ring := w
  refine ⟨Fin.snoc w 0, ?_⟩
  let v : Fin (n + 1) → q.ring := q.point.2
  have hw : ∑ i, w i * v i.castSucc = 1 := hw
  change ∑ i, (Fin.snoc w 0 : Fin (n + 1) → q.ring) i * v i = 1
  rw [Fin.sum_univ_castSucc]
  simpa using hw

/-- If the coordinates have no common zero, then locally the last one is invertible or the others
have no common zero. -/
theorem exists_isEtale_of_nonzeroCharts (h : nonzeroCharts F χ q) (P : PrimeSpectrum q.ring) :
    ∃ (q' : Chart (lineSum χ) F) (f : q' ⟶ q), (nonzeroCharts F (χ ∘ Fin.castSucc)
      ((chartMap (isAffineBundle_restrict χ).isSmooth).obj q') ∨ imagePart F (unitPart χ) q') ∧
        IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) := by
  obtain ⟨w, hw⟩ := h
  let v : Fin (n + 1) → q.ring := q.point.2
  have hw : ∑ i, w i * v i = 1 := hw
  rw [Fin.sum_univ_castSucc] at hw
  have key (s : q.ring) (hs : s ∉ P.asIdeal) : ∃ (q' : Chart (lineSum χ) F) (f : q' ⟶ q),
      IsUnit (f.algHom s) ∧ (∀ i, (q'.point.2 : Fin (n + 1) → q'.ring) i = f.algHom (v i)) ∧
        IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) := by
    have : Algebra.Etale q.ring (Localization.Away s) := .of_isLocalizationAway s
    refine ⟨_, q.ofEtaleMap (Localization.Away s),
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s, fun _ ↦ rfl,
      q.isEtale_ofEtaleMap _, ?_⟩
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).ge hs
  by_cases hP : v (Fin.last n) ∈ P.asIdeal
  · obtain ⟨q', f, ⟨u, hu⟩, hv, hf⟩ := key (∑ i : Fin n, w i.castSucc * v i.castSucc) fun h ↦
      P.2.ne_top ((Ideal.eq_top_iff_one _).2 (hw ▸ add_mem h (Ideal.mul_mem_left _ _ hP)))
    refine ⟨q', f, .inl ⟨fun i ↦ u⁻¹.1 * f.algHom (w i.castSucc), ?_⟩, hf⟩
    change ∑ i : Fin n, u⁻¹.1 * f.algHom (w i.castSucc) * (q'.point.2 : Fin (n + 1) → q'.ring) _ = 1
    simp_rw [hv, mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum]
    exact (congrArg _ hu.symm).trans u.inv_mul
  · obtain ⟨q', f, hu, hv, hf⟩ := key _ hP
    exact ⟨q', f, .inr ((imagePart_iff_of_bijective fun _ _ _ ↦ Function.bijective_id).2
      (mem_range_unitPart_iff.2 ((hv _).symm ▸ hu))), hf⟩

end lineSum

variable {F} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses k F ℓ) (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))

/-- The multiples of the product of the Chern classes of characters. -/
def ChernClasses.multiples : ∀ {n : ℕ} (_ : Fin n → Character S) (b : ℤ) (m : ℕ),
    Set (Ext X (constantSheaf F ℓ ∅ b) m)
  | 0, _, _, _ => Set.univ
  | n + 1, χ, b', m => {x | x = 0 ∨ ∃ (b : ℤ) (m' : ℕ) (hb : b + 1 = b') (hm : m' + 2 = m),
      ∃ y ∈ multiples (χ ∘ Fin.castSucc) b m', y.comp (C.chern (χ (Fin.last n)) hb) hm = x}

variable {n : ℕ} (χ : Fin n → Character S)
  (hχ : ∀ (i : Fin n) {b b' : ℤ} (hb : b + 1 = b') {n : ℕ} (y : Ext X (constantSheaf F ℓ ∅ b) n),
    y.comp (C.chern (χ i) hb) rfl = 0 → y = 0)

include hχ in
/-- If the products with the Chern classes are injective on the classes of a sheaf, then the classes
of the quotient of its inverse image that is supported on the zero section are the multiples of the
product of the Chern classes. -/
theorem lineSum.exists_thomQuotient [IsAlgClosed F] {π : Map (lineSum χ) S} (hπ : π.IsSmooth)
    (h : π = projection χ) :
    ∃ (Z : Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (t : (inverseImage hπ ℤ_[ℓ]).obj X ⟶ Z),
      IsOpenQuotient (nonzeroCharts_of_hom (F := F) (χ := χ)) t ∧ ∀ (b : ℤ) (m : ℕ),
        Function.Injective ((Ext.mk₀ t).precomp (constantSheaf F ℓ ∅ b) (zero_add m)) ∧
          ∀ x : Ext X (constantSheaf F ℓ ∅ b) m, (∃ z, (Ext.mk₀ t).comp z (zero_add m) =
            extMap ℤ_[ℓ] (inverseImage hπ ℤ_[ℓ]) (.refl _) (constantIso F hπ ℓ b) m x) ↔
              x ∈ C.multiples X χ b m := by
  induction n with
  | zero =>
    have h₀ (q : Chart (lineSum χ) F) (hq : nonzeroCharts F χ q) : ⊥ ∈ etaleTopology _ F q := by
      obtain ⟨w, hw⟩ := hq
      have hw : (0 : q.ring) = 1 := hw
      exact fun P ↦ (P.2.ne_top ((Ideal.eq_top_iff_one _).2 (hw ▸ P.1.zero_mem))).elim
    exact ⟨_, 𝟙 _, .of_isIso h₀ _, fun b m ↦ ⟨fun x y hxy ↦ by simpa using hxy,
      fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨_, Ext.mk₀_id_comp _⟩⟩⟩⟩
  | succ n ih =>
    have hπ' : (projection (χ ∘ Fin.castSucc)).IsSmooth := (isAffineBundle_projection _).isSmooth
    have hρ : (restrict χ Fin.castSucc).IsSmooth := (isAffineBundle_restrict χ).isSmooth
    obtain ⟨Z, s, hs, h'⟩ := ih (χ ∘ Fin.castSucc) (fun i ↦ hχ _) @hπ' rfl
    have hb (b : ℤ) (m : ℕ) := bijective_extMap hπ' (.refl _)
      (bijective_mapExtAddHom_constantSheaf (isAffineBundle_projection (χ ∘ Fin.castSucc)) X ∅) b m
    have hc {b b' : ℤ} (h : b + 1 = b') {m : ℕ} (x : Ext X (constantSheaf F ℓ ∅ b) m) :=
      extMap_comp_chern hπ' (.refl _) C (χ' := lastCharacter χ) (fun _ _ _ _ ↦ rfl) h x
    have hξ {b b' : ℤ} (h : b + 1 = b') {m : ℕ} (y : Ext Z (constantSheaf F ℓ ∅ b) m)
        (hy : y.comp (C.chern (lastCharacter χ) h) rfl = 0) : y = 0 := by
      obtain ⟨x, hx⟩ := (hb b m).2 ((Ext.mk₀ s).comp y (zero_add m))
      obtain rfl := hχ (Fin.last n) h x ((hb b' (m + 2)).1 (by
        rw [hc, hx, map_zero, Ext.comp_assoc _ _ _ (zero_add m) rfl (by rw [zero_add]), hy,
          Ext.comp_zero]))
      exact (h' b m).1 (hx.symm.trans ((map_zero _).trans (map_zero _).symm))
    obtain ⟨Z', t, ht, h''⟩ := QuotientStack.exists_thomQuotient @hρ Z
      (bijective_mapExtAddHom_constantSheaf (isAffineBundle_restrict χ) Z ∅) (isSmooth_unitPart χ)
      (restrict_comp_unitPart χ) (fun _ _ _ ↦ Function.bijective_id) (injective_onPoints_unitPart χ)
      C hξ
    obtain rfl : π = (projection (χ ∘ Fin.castSucc)).comp (restrict χ Fin.castSucc) := h
    have hbρ (Y : Sheaf (etaleTopology (lineSum (χ ∘ Fin.castSucc)) F) (ModuleCat.{0} ℤ_[ℓ]))
        (b : ℤ) (m : ℕ) := bijective_extMap hρ (.refl _)
      (bijective_mapExtAddHom_constantSheaf (isAffineBundle_restrict χ) Y ∅) b m
    have hi (b : ℤ) (m : ℕ) : Function.Injective ((Ext.mk₀ ((inverseImage hρ ℤ_[ℓ]).map s)).precomp
        (constantSheaf F ℓ ∅ b) (zero_add m)) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
      obtain ⟨y, rfl⟩ := (hbρ Z b m).2 y
      replace hy := (extMap_inverseImage_mk₀_comp hρ s b m y).trans hy
      rw [(h' b m).1 (((hbρ _ b m).1 (hy.trans (map_zero _).symm)).trans (map_zero _).symm),
        map_zero]
    let e := inverseImageCompIso hρ hπ' X
    have he {b : ℤ} {m : ℕ} (z : Ext Z' (constantSheaf F ℓ ∅ b) m)
        (x : Ext _ (constantSheaf F ℓ ∅ b) m) :
        (Ext.mk₀ (e.inv ≫ (inverseImage hρ ℤ_[ℓ]).map s ≫ t)).comp z (zero_add m) = x ↔
          (Ext.mk₀ ((inverseImage hρ ℤ_[ℓ]).map s)).comp ((Ext.mk₀ t).comp z (zero_add m))
            (zero_add m) = (Ext.mk₀ e.hom).comp x (zero_add m) := by
      constructor
      · rintro rfl
        simp
      · intro h
        rw [← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc, h]
        simp
    refine ⟨Z', e.inv ≫ (inverseImage hρ ℤ_[ℓ]).map s ≫ t, ?_, fun b m ↦ ⟨?_, fun x ↦ ?_⟩⟩
    · refine .iso_comp _ ((hs.inverseImage hρ).comp ht (fun _ ↦ nonzeroCharts_of_restrict χ)
        (fun _ ↦ nonzeroCharts_of_imagePart χ) fun q hq ↦ ⟨⟨fun q' _ ↦ _ ∨ _, ?_⟩,
          exists_isEtale_of_nonzeroCharts χ hq, fun _ _ h ↦ h⟩)
      exact fun {_ _ f} h g ↦
        h.imp (nonzeroCharts_of_hom ((chartMap hρ).map g)) (imagePart_of_hom g)
    · exact fun z z' hz ↦ (h'' b m).1 (hi b m (((he z _).1 hz).trans ((he z' _).1 rfl).symm))
    · refine (exists_congr fun z ↦ (he z _).trans
        (Eq.congr_right (extMap_extMap_inverseImage hρ hπ' X b m x).symm)).trans ⟨?_, ?_⟩
      · rintro ⟨z, hz⟩
        obtain ⟨y, hy⟩ := (hbρ Z b m).2 ((Ext.mk₀ t).comp z (zero_add m))
        rw [← hy, ← extMap_inverseImage_mk₀_comp, (hbρ _ b m).1.eq_iff] at hz
        obtain rfl | ⟨b', m', h₁, rfl, y, rfl⟩ := ((h'' b m).2 y).1 ⟨z, hy.symm⟩
        · rw [Ext.comp_zero, eq_comm, map_eq_zero_iff _ (hb b m).1] at hz
          exact .inl hz
        · obtain ⟨x', hx'⟩ := (hb b' m').2 ((Ext.mk₀ s).comp y (zero_add m'))
          refine .inr ⟨b', m', h₁, rfl, x', ((h' b' m').2 x').1 ⟨y, hx'.symm⟩, (hb _ _).1 ?_⟩
          rw [hc, hx', ← hz, Ext.comp_assoc _ _ _ (zero_add m') rfl (by rw [zero_add])]
      · rintro (rfl | ⟨b', m', h₁, rfl, x, hx, rfl⟩)
        · exact ⟨0, by rw [map_zero, map_zero, Ext.comp_zero, Ext.comp_zero]⟩
        · obtain ⟨y, hy⟩ := ((h' b' m').2 x).2 hx
          obtain ⟨z, hz⟩ := ((h'' b (m' + 2)).2 (y.comp (C.chern (lastCharacter χ) h₁) rfl)).2
            (.inr ⟨b', m', h₁, rfl, y, rfl⟩)
          refine ⟨z, ?_⟩
          rw [hz, ← extMap_inverseImage_mk₀_comp, hc, ← hy,
            Ext.comp_assoc _ _ _ (zero_add m') rfl (by rw [zero_add])]

end WebsterWilliamson.QuotientStack
