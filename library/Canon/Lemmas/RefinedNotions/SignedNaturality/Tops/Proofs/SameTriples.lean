/-
Perfect triples depend on the circles alone.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PerfectTriples

/-!
# Perfect triples of the same circles

A biholomorphism that carries three families of circles to three others, together with the almost
complex structures, carries products of hat tops that are hat tops.  So perfect triples depend
neither on the order of the circles of a family nor on their parameters.

## Main results

* `RefinedNotions.SignedNaturality.exists_isHatTop_product`: carried products of hat tops.
* `RefinedNotions.SignedNaturality.ArePerfect.of_range_eq`: perfect triples with the same circles.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Isotopy
open FurtherProofs.FloerNaturality
open StatementNotions (isTamedPath_of_mem)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Carried

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {m : Fin D.k} {m' : Fin D'.k}
  {h : D.Surface → D'.Surface} {i j l : Fin N} {i' j' l' : Fin N'} {W : C(D.Surface, Circle)}
  {W' : C(D'.Surface, Circle)} {F : Set (Fin D.d → Circle → D.Surface)}
  {F' : Set (Fin D'.d → Circle → D'.Surface)} {p : D.Generator i j → ℤˣ}
  {q : D.Generator j l → ℤˣ} {r : D.Generator i l → ℤˣ} {Δ : MultiAnalyticData D}
  {Δ' : MultiAnalyticData D'} {J : Fin N → Fin N → D.PathOn} {J' : Fin N' → Fin N' → D'.PathOn}
  {K : D.FamilyOn} {L : D'.FamilyOn} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {hij' : i' ≠ j'}
  {hjl' : j' ≠ l'} {hil' : i' ≠ l'}

/-- **Products of hat tops** that are hat tops are carried. -/
theorem exists_isHatTop_product
    (H₁ : HasCarriedSigns h (D.curve i) (D.curve j) (classTwist W F) p (D'.curve i') (D'.curve j')
      (classTwist W' F'))
    (H₂ : HasCarriedSigns h (D.curve j) (D.curve l) (classTwist W F) q (D'.curve j') (D'.curve l')
      (classTwist W' F'))
    (H₃ : HasCarriedSigns h (D.curve i) (D.curve l) (classTwist W F) r (D'.curve i') (D'.curve l')
      (classTwist W' F'))
    (hw : h (D.w m) = D'.w m') (hk : D.k = 1) (hk' : D'.k = 1)
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (h₁' : Δ'.IsRegularPath 3 i' j' hij' (J' i' j'))
    (h₂' : Δ'.IsRegularPath 3 j' l' hjl' (J' j' l'))
    (h₃' : Δ'.IsRegularPath 3 i' l' hil' (J' i' l')) (hL : Δ'.IsRegularFamily 3 J' i' j' l' L)
    (hi₁ : IntertwinesPaths h (J i j) (J' i' j')) (hi₂ : IntertwinesPaths h (J j l) (J' j' l'))
    (hi₃ : IntertwinesPaths h (J i l) (J' i' l'))
    (hKL : ∀ z, IntertwinesPaths h (fun _ => K z) fun _ => L z)
    (hl : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
    {s : torsionGenerators D m i j →₀ ℤ} {t : torsionGenerators D m j l →₀ ℤ}
    (hs : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J i j) s)
    (ht : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J j l) t)
    (hst : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J i l)
      (((absoluteRule _ _).twist (classTwist W F)).product m K _ _
        (torsionGenerators D m i l) s t)) :
    ∃ (s' : torsionGenerators D' m' i' j' →₀ ℤ) (t' : torsionGenerators D' m' j' l' →₀ ℤ),
      ((absoluteRule _ _).twist (classTwist W' F')).IsHatTop m' (J' i' j') s' ∧
      ((absoluteRule _ _).twist (classTwist W' F')).IsHatTop m' (J' j' l') t' ∧
      ((absoluteRule _ _).twist (classTwist W' F')).IsHatTop m' (J' i' l')
        (((absoluteRule _ _).twist (classTwist W' F')).product m' L _ _
          (torsionGenerators D' m' i' l') s' t') := by
  have : Finite (D'.Generator i' l') := (D'.pair i' l' hil').finite_generator
  have t₁ := isTamedPath_of_mem Δ hij h₁.path
  have joined := fun {a b : Fin N} (h : HasOneTorsionClass D m a b) => show
    ∀ x ∈ torsionGenerators D m a b, ∀ y ∈ torsionGenerators D m a b,
      joinedPoints (D.curve a) (D.curve b) x y from fun x hx y hy =>
        joinedPoints_of_hasOneTorsionClass h ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨ι₁, -, hι₁⟩ := H₁.exists_torsion (m := m) hw hk hk' hij hij'
  obtain ⟨ι₂, -, hι₂⟩ := H₂.exists_torsion (m := m) hw hk hk' hjl hjl'
  obtain ⟨ι₃, hb₃, hι₃⟩ := H₃.exists_torsion (m := m) hw hk hk' hil hil'
  obtain ⟨δ, hδ⟩ := H₁.exists_parity_eq_add t₁ (joined hs.hasOneTorsionClass)
  obtain ⟨κ, hκ⟩ := exists_triangles_eq hij' hjl' hil' H₁ H₂ H₃ hw hk h₁ h₂ h₃ hK hL hKL hl
    (joined hs.hasOneTorsionClass) (joined ht.hasOneTorsionClass) (joined hst.hasOneTorsionClass) hδ
  -- the sign change of the odd points accounts for the parity of the first corner
  let ε : torsionGenerators D m j l → ℤˣ := fun y =>
    q y.1 * ((-1) ^ ((absoluteRule _ _).parity (D.curve j) (D.curve l) y.1).val) ^ δ.val
  have e : signedChains ι₂ (fun y => q y.1)
      ((((absoluteRule _ _).twist (classTwist W F)).involution _ ^ δ.val) t) =
        signedChains ι₂ ε t := by
    refine LinearMap.congr_fun (f := (signedChains ι₂ fun y => q y.1) ∘ₗ _)
      (Finsupp.lhom_ext fun y n => ?_) t
    rw [LinearMap.comp_apply, SignRule.involution_pow_single, signedChains_single,
      signedChains_single]
    have := (by decide : ∀ δ p : ZMod 2, (-1 : ℤ) ^ ((δ.val : ZMod 2) * p).val =
      ((-1) ^ p.val) ^ δ.val) δ ((absoluteRule _ _).parity (D.curve j) (D.curve l) y.1)
    refine congrArg (Finsupp.single _) ?_
    simp only [ε, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← this]
    exact (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))
  refine ⟨_, _, H₁.isHatTop hw t₁ (isTamedPath_of_mem Δ' hij' h₁'.path) hi₁ hk hk' hij hij' hι₁ hs,
    H₂.isHatTop hw (isTamedPath_of_mem Δ hjl h₂.path) (isTamedPath_of_mem Δ' hjl' h₂'.path) hi₂ hk
      hk' hjl hjl' hι₂ (ht.involution_pow (isLawful_twist_absoluteRule _ _) h₂ δ.val), ?_⟩
  have e' : ((absoluteRule _ _).twist (classTwist W' F')).product m' L _ _
      (torsionGenerators D' m' i' l') (signedChains ι₁ (fun x => p x.1) s) (signedChains ι₂ ε t) =
        κ • signedChains ι₃ (fun v => r v.1)
          (((absoluteRule _ _).twist (classTwist W F)).product m K _ _ _ s t) :=
    productMap_signedChains hb₃ (fun x y v => (hκ x.1 x.2 y.1 y.2 v.1 v.2 (hι₁ x) (hι₂ y)
      (hι₃ v)).trans (by
        refine congrArg (· * _) ?_
        simp only [ε, Units.val_mul]
        ring)) s t
  rw [e, e']
  exact (H₃.isHatTop hw (isTamedPath_of_mem Δ hil h₃.path) (isTamedPath_of_mem Δ' hil' h₃'.path) hi₃
    hk hk' hil hil' hι₃ hst).units_smul κ

end Carried

variable {E : PointedDiagram}

/-- **Perfect triples depend on the circles alone.** -/
theorem ArePerfect.of_range_eq {c c' : Fin 3 → Fin E.d → Circle → E.Surface} (h : ArePerfect E c)
    (hd : ∀ i, IsDiagramFamily E (c' i)) (hr : ∀ i, range (range ∘ c' i) = range (range ∘ c i)) :
    ArePerfect E c' := by
  obtain ⟨hF, hB, H⟩ := h
  obtain ⟨π, hπ⟩ := hF.exists_perm hd hr
  have hF' := hF.of_range_eq hd hr
  have hB' := hB.of_range_eq hF hd hr hF'
  have hk : E.k = 1 := hB.k_eq
  have : Subsingleton (Fin hF'.multi.k) := by
    rw [show hF'.multi.k = 1 from hk]
    infer_instance
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨p, H₁⟩ := exists_hasCarriedSigns_of_perm hF hF' hπ h01
  obtain ⟨q, H₂⟩ := exists_hasCarriedSigns_of_perm hF hF' hπ h12
  obtain ⟨r, H₃⟩ := exists_hasCarriedSigns_of_perm hF hF' hπ h02
  obtain ⟨Δ⟩ := hF'.multi.nonempty_multiAnalyticData
  obtain ⟨P, hP'⟩ := exists_regularPath Δ h01
  obtain ⟨Q, hQ'⟩ := exists_regularPath Δ h12
  obtain ⟨R, hR'⟩ := exists_regularPath Δ h02
  have hP := isRegularPath_dataOfPerm hF hF' hπ hP'
  have hQ := isRegularPath_dataOfPerm hF hF' hπ hQ'
  have hR := isRegularPath_dataOfPerm hF hF' hπ hR'
  obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver (dataOfPerm hF hF' hπ Δ) h01 h12 h02 hP hQ hR
  have hK' : IsFamilyOver Δ 0 1 2 P Q R K :=
    ⟨hasRegularTriangles_of_perm (hπ 0) (hπ 1) (hπ 2) hK.1, hK.2.imp fun T hT =>
      ⟨hT.1, isTriangleFamily_of_perm (hπ 0) (hπ 1) (hπ 2) hT.2⟩⟩
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq h01 h12 P Q R
  let m : Fin hF.multi.k := ⟨0, hB.k_eq ▸ one_pos⟩
  let m' : Fin hF'.multi.k := m
  obtain ⟨s, hs⟩ := hasHatTop_of_systemsJoined hk (hB.isAdmissible.pair h01) (hB.joined 0 1) hP
    (m := m)
  obtain ⟨t, ht⟩ := hasHatTop_of_systemsJoined hk (hB.isAdmissible.pair h12) (hB.joined 1 2) hQ
    (m := m)
  have hst := H m (dataOfPerm hF hF' hπ Δ) hP hQ hR hK hs ht
  obtain ⟨s', t', k₁, k₂, k₃⟩ := exists_isHatTop_product (D := hF.multi) (D' := hF'.multi) (m := m)
    (m' := m') H₁ H₂ H₃ rfl hk hk hP hQ hR hK hP' hQ' hR' hK' (intertwinesPaths_refl _)
    (intertwinesPaths_refl _) (intertwinesPaths_refl _) (fun z => intertwinesPaths_refl _)
    (inf_le_left.trans_eq (windingSpan_eq_of_systemsJoined (hB.joined 1 2)).symm)
    (by rwa [SignRule.twist_classTwist_empty]) (by rwa [SignRule.twist_classTwist_empty])
    (by rwa [SignRule.twist_classTwist_empty])
  rw [SignRule.twist_classTwist_empty] at k₁ k₂ k₃
  exact ⟨hF', hB', fun m'' => Subsingleton.elim m' m'' ▸
    hasTopProducts_of_isHatTop hB' hP' hQ' hR' hK' k₁ k₂ k₃⟩

/-- Perfect triples with the same circles. -/
theorem IsPerfectTriple.of_range_eq {a b c a' b' c' : Fin E.d → Circle → E.Surface}
    (h : IsPerfectTriple E a b c) (ha : IsDiagramFamily E a') (hb : IsDiagramFamily E b')
    (hc : IsDiagramFamily E c') (ea : range (range ∘ a') = range (range ∘ a))
    (eb : range (range ∘ b') = range (range ∘ b)) (ec : range (range ∘ c') = range (range ∘ c)) :
    IsPerfectTriple E a' b' c' :=
  ArePerfect.of_range_eq h (Fin.forall_fin_succ.2 ⟨ha, Fin.forall_fin_two.2 ⟨hb, hc⟩⟩)
    (Fin.forall_fin_succ.2 ⟨ea, Fin.forall_fin_two.2 ⟨eb, ec⟩⟩)

end RefinedNotions.SignedNaturality
