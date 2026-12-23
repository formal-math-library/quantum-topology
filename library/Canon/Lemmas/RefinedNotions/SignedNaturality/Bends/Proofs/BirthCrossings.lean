/-
Births of a pair of circles over a long neck, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BirthLongNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.MarkedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.BirthNeckHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleTurnHoms

/-!
# Births over a long neck

Three families of circles are off a disc, the second one of lower circles and the two others of
related upper ones.  They get one more circle each on a torus in the place of the disc, so that the
lower circle and one of the upper ones are a thin pair.  Over a marked surface with a long neck the
exchange of the other upper circle for this one is a monomorphism of the signed groups.

## Main results

* `RefinedNotions.SignedNaturality.IsLongNeck.eventually_hasMonoUpperHom`: births near a long neck.
* `RefinedNotions.SignedNaturality.exists_mono_circleTurnHom`: births of the circles of a surface.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove circleComplex
open FurtherProofs.NeckTriangles Topology
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Corners of all families** in another order. -/
theorem IsUpperCorner.of_face {n N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {e : Fin n → Fin N}
    {he : Function.Injective e} {hn : 2 ≤ n} {i j l : Fin n} {S₁ : Set (D.Generator (e i) (e j))}
    {S₃ : Set (D.Generator (e i) (e l))}
    (H : IsUpperCorner (D.face e he hn) m (i := i) (j := j) (l := l) S₁ S₃)
    (hs : Function.Surjective e) : IsUpperCorner D m S₁ S₃ := by
  have h := H.product
  have e' : (⋃ a, familySet (D.face e he hn).curve a) = ⋃ a, familySet D.curve a :=
    hs.iUnion_comp fun i => ⋃ m, range (D.curve i m)
  refine ⟨⟨⟨he.ne h.ne.1, he.ne h.ne.2.1, he.ne h.ne.2.2⟩, h.one, h.fst, h.snd, h.top,
    fun x hx y hy v hv ψ ψ' μ h₁ h₂ h₃ h₄ => ?_, fun hf μ x hx y hy v hv => ?_⟩, H.joined⟩
  · rw [← e'] at h₄ ⊢
    exact h.triangles x hx y hy v hv ψ ψ' μ h₁ h₂ h₃ h₄
  · rw [← e']
    exact h.finite hf μ x hx y hy v hv

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Neck

variable {D W : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {Δ : MultiAnalyticData D}
  {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {δ : Fin 3 → Circle → AngleTorus}
  {Δ₁ : MultiAnalyticData W} {J₁ : Fin 3 → Fin 3 → W.PathOn}
  {o : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}

/-- **Births near a long neck**: the morphism of a hat top of the third and the first family is a
monomorphism if that of the surface is one. -/
theorem IsLongNeck.eventually_hasMonoUpperHom (h : IsLongNeck V Δ J K δ W Δ₁ J₁ o) (hk : D.k = 1)
    {N : ℕ} (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m : Fin D.k}
    {m' : Fin W.k} (hVm : V 0 2 = torsionGenerators D m 0 2) {u : C(D.Surface, Circle)}
    {u' : C(W.Surface, Circle)} (hu : IsMapAbove u u')
    {A : Set (Fin D.d → Circle → D.Surface)} {A' : Set (Fin W.d → Circle → W.Surface)}
    (hA : ∀ i, D.curve i ∈ A ↔ W.curve i ∈ A')
    (htop : ((absoluteRule _ _).twist (classTwist u A)).HasHatTop m 2 0 fun s => J 0 2 (1 - s))
    {S₁' : Set (W.Generator 1 2)} {S₃' : Set (W.Generator 1 0)}
    (h₁ : ∀ x p hp, o 1 2 x p hp ∈ S₁' ↔ x ∈ V 1 2)
    (h₃ : ∀ x p hp, o 1 0 x p hp ∈ S₃' ↔ x ∈ swapSet (V 0 1))
    (H : IsUpperCorner D m (V 1 2) (swapSet (V 0 1))) (H' : IsUpperCorner W m' S₁' S₃')
    (hmono : ∀ φ : (((absoluteRule _ _).twist (classTwist u A)).pathComplex m (J 1 2)
        (V 1 2)).group ⟶ (((absoluteRule _ _).twist (classTwist u A)).pathComplex m
          (fun s => J 0 1 (1 - s)) (swapSet (V 0 1))).group,
      ((absoluteRule _ _).twist (classTwist u A)).IsUpperHom Δ m H.product.ne.2.1 (J 1 2)
        (fun s => J 0 1 (1 - s)) φ → Mono φ) :
    ∀ᶠ P in nearPaths Δ₁ (i := 1) (j := 2) (by decide) (J₁ 1 2) ×ˢ
        nearPaths Δ₁ (i := 1) (j := 0) (by decide) (fun s => J₁ 0 1 (1 - s)),
      Δ₁.IsRegularPath 3 1 2 (by decide) P.1 → Δ₁.IsRegularPath 3 1 0 (by decide) P.2 →
      SignRule.HasMonoUpperHom ((absoluteRule _ _).twist (classTwist u' A')) Δ₁ m'
        H.product.ne.2.1 S₁' S₃' P.1 P.2 := by
  obtain @⟨T, hT, J, K, S, B, C, O, ρ, t, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, hs, hρ⟩ := h
  obtain ⟨hW, hW'⟩ := hu.apply
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  obtain rfl : m' = m := this.elim m' m
  exact eventually_mono_isUpperHom h hd hT hk hW hW' hA rfl rfl hs hρ hN hN' hV hVm htop h₁ h₃ H H'
    hmono

end Neck

section Marked

variable {D : MultiDiagram 3} {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} {u : C(D.Surface, Circle)} {u' : C((N.model hc hδ).Surface, Circle)}
  {S : ∀ i j, Set (D.Generator i j)} {Z : MarkedSurface D.Surface}
  {X : MarkedSurface (N.model hc hδ).Surface} {Δ : MultiAnalyticData (markedMulti D Z)}
  {J : Fin 3 → Fin 3 → (markedMulti D Z).PathOn} {K : (markedMulti D Z).FamilyOn}
  {Δ' : MultiAnalyticData (N.model hc hδ)}
  {J' : Fin 3 → Fin 3 → (markedMulti (N.model hc hδ) X).PathOn} {m : Fin D.k}
  {S₁' : Set ((N.model hc hδ).Generator 1 2)} {S₃' : Set ((N.model hc hδ).Generator 1 0)}

/-- **Births near a long neck over marked surfaces**, where the second family is that of the lower
circles. -/
theorem IsLongNeck.eventually_hasMonoUpperHom_marked
    (h : IsLongNeck (middleSets (D := markedMulti D Z) m fun i j => markedPoint D Z i j '' S i j) Δ
      J K δ (markedMulti (N.model hc hδ) X) (markedMultiData X Δ') J' (markedOver N hc Z hδ X))
    (H : IsSideSetting D m .minus {1} {0, 2} S)
    (A₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (S 1 2) S₁')
    (A₃ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (S 1 0) S₃')
    (H' : IsUpperCorner (markedMulti (N.model hc hδ) X) m (markedPoint (N.model hc hδ) X 1 2 '' S₁')
      (markedPoint (N.model hc hδ) X 1 0 '' S₃'))
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) :
    ∀ᶠ P in nearPaths (markedMultiData X Δ') (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths (markedMultiData X Δ') (i := 1) (j := 0) (by decide) (fun s => J' 0 1 (1 - s)),
      (markedMultiData X Δ').IsRegularPath 3 1 2 (by decide) P.1 →
      (markedMultiData X Δ').IsRegularPath 3 1 0 (by decide) P.2 →
      SignRule.HasMonoUpperHom (D := markedMulti (N.model hc hδ) X) (sideRule u' {1} X)
        (markedMultiData X Δ') m (show (2 : Fin 3) ≠ 0 by decide)
        (markedPoint (N.model hc hδ) X 1 2 '' S₁') (markedPoint (N.model hc hδ) X 1 0 '' S₃') P.1
        P.2 := by
  have H₁ := H.marked Z
  have H₂ := H₁.of_minus .hat
  obtain ⟨hV, n, hn, hn'⟩ := H₁.exists_lowBounds
  have hA : ∀ i, (markedMulti D Z).curve i ∈ (markedMulti D Z).curve '' {1} ↔
      (markedMulti (N.model hc hδ) X).curve i ∈ (markedMulti (N.model hc hδ) X).curve '' {1} :=
    fun i => (injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm
  have hne : ∀ b ∈ ({0, 2} : Set (Fin 3)), (markedMulti D Z).curve b ∉
      (markedMulti D Z).curve '' {1} := fun b hb h =>
    H₂.ne b ((injective_curve (markedMulti D Z)).mem_set_image.1 h) b hb rfl
  have h0 : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := .inl rfl
  have h2 : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := .inr rfl
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have r02 := isRegularPath_reverse (h.isRegularPath (show (0 : Fin 3) < 2 by decide))
  have r01 := isRegularPath_reverse (h.isRegularPath (show (0 : Fin 3) < 1 by decide))
  have r12 := h.isRegularPath (show (1 : Fin 3) < 2 by decide)
  have htop := ((hasTops_of_isSide (markedMulti D Z) Δ m {0, 2} H.one H₂.upper).twist
    (u.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
      fun a ha b hb => iff_of_false (hne a ha) (hne b hb)).hasHatTop h2 h0 r02
  exact h.eventually_hasMonoUpperHom H.one hn hn' hV rfl (isMapAbove_marked hu hu' Z X) hA htop
    (fun x p hp => markedOver_mem_iff Z X hp A₁ x) (fun x p hp => markedOver_mem_iff Z X hp A₃ x)
    (isUpperCorner (H₂.halfUpper rfl) Δ h2 h0 h20) H' fun φ hφ =>
      @IsIso.mono_of_iso _ _ _ _ φ (isIso_upper_of_isSideSetting H₂ (mem_singleton 1) h2 h0
        (mem_image_of_mem _ (mem_singleton 1)) (hne 2 h2) (hne 0 h0) r12 r01 hφ)

end Marked

/-- A monomorphism over a marked surface is one of the groups of the paths. -/
theorem SignRule.HasMonoUpperHom.exists_isSurfaceUpperHom {N : ℕ} {M : MultiDiagram N}
    {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {W : C(M.Surface, Circle)}
    {T : Set (Fin N)} {m : Fin M.k} {X : MarkedSurface M.Surface} {Δ : MultiAnalyticData M}
    {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} {P R : MarkedPath (M := M) X}
    (h : SignRule.HasMonoUpperHom (D := markedMulti M X) (sideRule W T X) (markedMultiData X Δ) m
      hjl (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃) P R) (hi : i ∈ T) (hj : j ∉ T)
    (hl : l ∉ T) : ∃ φ, IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ ∧ Mono φ := by
  obtain ⟨ψ, hψ, hm⟩ := h
  have h₁ := isCarriedBy_surfaceComplex (W := W) (m := m) hij hi hj P S₁
  have h₃ := isCarriedBy_surfaceComplex (W := W) (m := m) hil hi hl R S₃
  have := h₁.isIso_hom ((markedPoint M X i j).image S₁).surjective
  have := h₃.isIso_hom ((markedPoint M X i l).image S₃).surjective
  exact ⟨ClassComplex.hom _ h₁.isMap ≫ ψ ≫ inv (ClassComplex.hom _ h₃.isMap),
    ⟨ψ, h₁, h₃, hψ, by simp⟩, inferInstance⟩

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {m : Fin E.k} {u : C(E.Surface, Circle)}
  {u' : C((N.model hc).Surface, Circle)} {a : Fin 3 → CircleFamily E} {S : TupleSystem E}

/-- **Births are monomorphisms**: the exchange of the upper circle of the torus for a circle near
the lower one. -/
theorem exists_mono_circleTurnHom
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) (H : AreFamilies E a)
    (ha : ∀ i, N.Misses (a i)) (hS : IsSideSetting H.multi m .minus {1} {0, 2} (H.gens S)) :
    ∃ T : MarkedCircles, T.IsThinTriple ∧ ∀ {S' S₂' : TupleSystem (N.model hc)},
      AreTuplesAbove H ha T.isTorusSystem 1 2 S S' → AreTuplesAbove H ha T.isTorusSystem 1 0 S S₂' →
      ∀ h : AreTurned (E := N.model hc) u' m S' S₂' ![N.addCircle hc (a 1) (T.circle 1),
        N.addCircle hc (a 2) (T.circle 2), N.addCircle hc (a 0) (T.circle 0)] ![0, 1, 2],
        have H' := H.addCircle N hc ha T.isTorusSystem
        ∃ (X : MarkedSurface (N.model hc).Surface)
          (r : CirclePath (E := N.model hc) S' (H'.isDiagramFamily 1) (H'.isDiagramFamily 2)
            (H'.crosses 1 2 (by decide)) X)
          (q : CirclePath (E := N.model hc) S₂' (H'.isDiagramFamily 1) (H'.isDiagramFamily 0)
            (H'.crosses 1 0 (by decide)) X),
          Mono (circleTurnHom (E := N.model hc) u' m h r q) := by
  have i12 : (1 : Fin 3) ≠ 2 := by decide
  have i10 : (1 : Fin 3) ≠ 0 := by decide
  obtain ⟨Δ, hΔ⟩ := exists_quietData (M := N)
    (N := ⟨c, hc.target, disjoint_source_of_shrunk hc N.disjoint⟩) hc H ha
  obtain ⟨T, hT', Z, X, Δ', J', J, K, hpath, hneck⟩ :=
    exists_birthLongNeck (N := N.ofFamilies H ha) hc hS hΔ
  refine ⟨T, hT', fun {S' S₂'} A₁ A₃ h => ?_⟩
  let K' := H.addCircle N hc ha T.isTorusSystem
  have e : ![N.addCircle hc (a 1) (T.circle 1), N.addCircle hc (a 2) (T.circle 2),
      N.addCircle hc (a 0) (T.circle 0)] =
        (fun i => N.addCircle hc (a i) (T.circle i)) ∘ ![1, 2, 0] :=
    funext fun i => by fin_cases i <;> rfl
  have h' : AreTurned (E := N.model hc) u' m S' S₂'
    ((fun i => N.addCircle hc (a i) (T.circle i)) ∘ ![1, 2, 0]) ![0, 1, 2] := e ▸ h
  have hcor : IsUpperCorner (markedMulti K'.multi X) m
      (markedPoint K'.multi X 1 2 '' K'.gens S' 1 2)
      (markedPoint K'.multi X 1 0 '' K'.gens S₂' 1 0) :=
    IsUpperCorner.of_face (D := markedMulti K'.multi X) (e := ![1, 2, 0]) (he := by decide)
      (hn := by norm_num) (i := 0) (j := 1) (l := 2)
      (h'.hasChangedHoms (i := 0) (j := 1) (l := 2) (hij := by decide) (hjl := by decide)
        (hil := by decide) rfl rfl rfl X).corner (by decide)
  obtain ⟨U, hU, U', hU', key⟩ := eventually_prod_iff.1
    (hneck.eventually_hasMonoUpperHom_marked (N := N.ofFamilies H ha) hS A₁ A₃ hcor hu hu')
  obtain ⟨P, hP, hPU⟩ := ((frequently_isRegularPath (markedMultiData (M := K'.multi) X Δ') i12
    (hpath 1 2 (by decide))).and_eventually hU).exists
  obtain ⟨Q, hQ, hQU⟩ := ((frequently_isRegularPath (markedMultiData (M := K'.multi) X Δ') i10
    (isNearlySymmetricPathFor_reverse _ (hpath 0 1 (by decide)))).and_eventually hU').exists
  obtain ⟨φ, hφ, hm⟩ := (key hPU hQU hP hQ).exists_isSurfaceUpperHom (M := K'.multi) (T := {1})
    (hij := i12) (hil := i10) rfl (by decide) (by decide)
  let r : CirclePath (E := N.model hc) S' (K'.isDiagramFamily 1) (K'.isDiagramFamily 2)
    (K'.crosses 1 2 i12) X := ⟨Δ'.pairData 1 2 i12, lowPathOf (K'.gens S' 1 2) hP⟩
  let q : CirclePath (E := N.model hc) S₂' (K'.isDiagramFamily 1) (K'.isDiagramFamily 0)
    (K'.crosses 1 0 i10) X := ⟨Δ'.pairData 1 0 i10, lowPathOf (K'.gens S₂' 1 0) hQ⟩
  have e' : circleTurnHom (E := N.model hc) u' m h r q = φ :=
    circleTurnHom_eq (E := N.model hc) u' m K' (i := 1) (j := 2) (l := 0) (T := {1})
      (hjl := by decide) h rfl (by decide) (by decide) hP hQ hφ
  exact ⟨X, r, q, e' ▸ hm⟩

end RefinedNotions.SignedNaturality
