/-
Signs of discs with a crossing added, for circles that are carried to others.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.PlacedMap
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.SidedCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.AppendedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.PairCharacters
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MatchedSystems

/-!
# Carried signs and appended circles

Two families of circles of a surface are carried to another one, and one more circle is appended to
each of them there.  Biholomorphisms carry both surfaces to others where the new circles are last.
Then the absolute signs of discs with the crossing of the new circles added are those of the discs,
up to the signs with which the generators are carried and those of the last angles.

## Main results

* `RefinedNotions.SignedNaturality.isBorderImage_push`: carried images at the border.
* `RefinedNotions.SignedNaturality.isAppendedPair_push`: carried pairs of circles.
* `RefinedNotions.SignedNaturality.disc_classTwist_of_isBorderImage`: the characters of classes.
* `RefinedNotions.SignedNaturality.sign_extendBorder_eq`: the absolute signs.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FarFloer.ContactIndependence FloerAnalysis
open FloerTheory.ConjugationDegree (contMDiffOn_omega)
open FloerAnalysis.Orientation Supplements.ContactIndependence
open FloerAnalysis.Degeneration (Gen Cls)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

section Images

variable {d d' : ℕ} {X X₁ Y Y₁ : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X₁] [ChartedSpace (Fin d → ℂ) X₁] [TopologicalSpace Y]
  [ChartedSpace (Fin d' → ℂ) Y] [TopologicalSpace Y₁] [ChartedSpace (Fin d' → ℂ) Y₁]
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X₁)
  (Ψ : Y ≃ₘ^∞⟮𝓘(ℝ, Fin d' → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ Y₁)

/-- The chain rule for a map between two diffeomorphisms, at every point. -/
theorem mfderiv_push (F : X → Y) (m : X) (v : Fin d → ℂ) :
    (show Fin d' → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) (Ψ ∘ F ∘ Φ.symm) (Φ m)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ m v)) =
      mfderiv 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d' → ℂ) Ψ (F m)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F m v) := by
  have hΦ := Φ.mdifferentiable (by simp) m
  have e : (Ψ ∘ F ∘ Φ.symm) ∘ Φ = Ψ ∘ F :=
    funext fun q => congrArg (fun p => Ψ (F p)) (Φ.symm_apply_apply q)
  by_cases h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F m
  · have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) (Ψ ∘ F ∘ Φ.symm) (Φ m) :=
      (Ψ.mdifferentiable (by simp) _).comp (Φ m) (MDifferentiableAt.comp (Φ m)
        (by rwa [Φ.symm_apply_apply]) (Φ.symm.mdifferentiable (by simp) _))
    have h2 := mfderiv_comp m h1 hΦ
    rw [e, mfderiv_comp m (Ψ.mdifferentiable (by simp) (F m)) h] at h2
    exact (DFunLike.congr_fun h2 v).symm
  · have h' : ¬MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) (Ψ ∘ F ∘ Φ.symm) (Φ m) :=
      fun h' => h (by
        have := (Ψ.symm.mdifferentiable (by simp) _).comp m (h'.comp m hΦ)
        rwa [e, show Ψ.symm ∘ Ψ ∘ F = F from funext fun q => Ψ.symm_apply_apply _] at this)
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    exact (map_zero (mfderiv 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d' → ℂ) Ψ (F m))).symm

variable {F : X → Y} {κ : Fin d ↪ Fin d'} {r : StripRep d X} {r' : StripRep d' Y}

/-- An image at a point, carried by diffeomorphisms. -/
theorem isImageAt_push {q : ℝ × ℝ} (h : IsImageAt F κ r r' q) :
    IsImageAt (Ψ ∘ F ∘ Φ.symm) κ (pushRep Φ r) (pushRep Ψ r') q := by
  refine ⟨?_, fun v => ?_⟩
  · show Ψ (r'.map q) = Ψ (F (Φ.symm (Φ (r.map q))))
    rw [Φ.symm_apply_apply, h.1]
  · show mfderiv 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d' → ℂ) Ψ (r'.map q) (r'.frame q (extendCoord κ v)) = _
    rw [h.2, h.1]
    exact (mfderiv_push Φ Ψ F _ _).symm

/-- **An image at the border**, carried by diffeomorphisms. -/
theorem isBorderImage_push (h : IsBorderImage F κ r r') :
    IsBorderImage (Ψ ∘ F ∘ Φ.symm) κ (pushRep Φ r) (pushRep Ψ r') :=
  ⟨fun t => ⟨isImageAt_push Φ Ψ (h.1 t).1, isImageAt_push Φ Ψ (h.1 t).2⟩,
    fun s hs σ => (h.2 s hs σ).mono fun _ => isImageAt_push Φ Ψ⟩

end Images

section Pieces

variable {S S₁ S' S₁' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S₁]
  [ChartedSpace ℂ S₁] [RiemannSurface S₁] [TopologicalSpace S'] [ChartedSpace ℂ S']
  [TopologicalSpace S₁'] [ChartedSpace ℂ S₁'] [RiemannSurface S₁'] {d n : ℕ}

/-- A partial map of two surfaces, carried by maps of both. -/
def pushPiece (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁) (τ' : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁')
    (e : OpenPartialHomeomorph S S') : OpenPartialHomeomorph S₁ S₁' :=
  (τ.symm.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph τ'.toHomeomorph

variable {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁} {τ' : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁'} {e : OpenPartialHomeomorph S S'}
  {W A B : Set S'} {c : S'} {a b : Fin d → Circle → S} {a' b' : Fin n → Circle → S'}
  {a₁ b₁ : Fin d → Circle → S₁} {a₁' b₁' : Fin (d + 1) → Circle → S₁'}

/-- **An appended pair of circles**, carried by biholomorphisms, with the new circles last. -/
theorem isAppendedPair_push (h : IsAppendedPair e W A B c a b a' b') (ha : CarriesCircles τ a a₁)
    (hb : CarriesCircles τ b b₁) (hae : ∀ k, a₁' k.castSucc = pushPiece τ τ' e ∘ a₁ k)
    (hbe : ∀ k, b₁' k.castSucc = pushPiece τ τ' e ∘ b₁ k)
    (hA : range (a₁' (Fin.last d)) = τ' '' A) (hB : range (b₁' (Fin.last d)) = τ' '' B) :
    IsAppendedPair (pushPiece τ τ' e) (τ' '' W) (τ' '' A) (τ' '' B) (τ' c) a₁ b₁ a₁' b₁' := by
  have hs : ∀ {a : Fin d → Circle → S} {a₁ : Fin d → Circle → S₁}, CarriesCircles τ a a₁ →
      (∀ i, range (a i) ⊆ e.source) → ∀ i, range (a₁ i) ⊆ (pushPiece τ τ' e).source := by
    rintro a a₁ ⟨π, hπ⟩ hs i q hq
    obtain ⟨p, hp, rfl⟩ := (hπ i).le hq
    show τ.symm (τ p) ∈ e.source
    rw [τ.symm_apply_apply]
    exact hs _ hp
  have hr : ∀ {a₁ : Fin d → Circle → S₁} {a₁' : Fin (d + 1) → Circle → S₁'} {A : Set S'},
      (∀ k, a₁' k.castSucc = pushPiece τ τ' e ∘ a₁ k) → range (a₁' (Fin.last d)) = τ' '' A →
        range (range ∘ a₁') =
          insert (τ' '' A) (range fun i => pushPiece τ τ' e '' range (a₁ i)) := by
    intro a₁ a₁' A hae hA
    ext q
    show (∃ k, range (a₁' k) = q) ↔ _
    simp only [Fin.exists_fin_succ', hae, hA, range_comp, mem_insert_iff, mem_range]
    exact or_comm.trans (or_congr_left eq_comm)
  exact
    { contMDiffOn := contMDiffOn_omega (pushPiece τ τ' e).open_source
        ((τ'.mdifferentiable (by simp)).comp_mdifferentiableOn
          ((h.contMDiffOn.mdifferentiableOn (by simp)).comp
            (τ.symm.mdifferentiable (by simp)).mdifferentiableOn fun _ h => h))
      contMDiffOn_symm := contMDiffOn_omega (pushPiece τ τ' e).open_target
        ((τ.mdifferentiable (by simp)).comp_mdifferentiableOn
          ((h.contMDiffOn_symm.mdifferentiableOn (by simp)).comp
            (τ'.symm.mdifferentiable (by simp)).mdifferentiableOn fun _ h => h))
      isOpen := τ'.toHomeomorph.isOpenMap _ h.isOpen
      disjoint := by
        refine disjoint_left.2 ?_
        rintro _ hq ⟨w, hw, rfl⟩
        refine disjoint_left.1 h.disjoint ?_ hw
        have : τ'.symm (τ' w) ∈ e.target := hq
        rwa [τ'.symm_apply_apply] at this
      lower_new := image_mono h.lower_new
      upper_new := image_mono h.upper_new
      inter_eq := by
        rw [← image_inter (f := τ') τ'.injective, h.inter_eq, image_singleton]
      lower_source := hs ha h.lower_source
      upper_source := hs hb h.upper_source
      lower_eq := hr hae hA
      upper_eq := hr hbe hB }

end Pieces

section Characters

open EdgeSigns

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'} {W : C(S, Circle)} {W' : C(S', Circle)}

/-- **The characters of two classes** with representatives that are images at the border: they agree
when the maps to the circle do on the tori. -/
theorem disc_classTwist_of_isBorderImage {x y : Gen a b} {x' y' : Gen a' b'} {φ : Cls a b x y}
    {φ' : Cls a' b' x' y'} {F : SymmetricProductSpace S d → SymmetricProductSpace S' d'}
    {κ : Fin d ↪ Fin d'} {r : StripRep d (SymmetricProductSpace S d)}
    {r' : StripRep d' (SymmetricProductSpace S' d')} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (him : IsBorderImage F κ r r') (hx : F x.1 = x'.1) (hy : F y.1 = y'.1)
    (hW : ∀ z ∈ torus (range ∘ a) ∪ torus (range ∘ b),
      ClassExistence.productMap W' (F z) = ClassExistence.productMap W z)
    (hab : b ≠ a) (hab' : b' ≠ a') :
    (classTwist W' {a'}).disc φ' = (classTwist W {a}).disc φ := by
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, -⟩ := hr'
  refine congrArg₂ (· * ·)
    (edgeSign_edgeMap_congr (isEdge_disc true) (isEdge_disc true) (by simp) hu hv fun q => ?_)
    (edgeSign_edgeMap_congr (isEdge_disc false) (isEdge_disc false) (by simp [hab, hab']) hu hv
      fun q => ?_)
  · rw [him.eq_on_circle hu hv hx hy hru hrv (norm_arc q)]
    exact hW _ (Or.inl ((isEdge_disc true).mem u hu q))
  · rw [him.eq_on_circle hu hv hx hy hru hrv (norm_arc q)]
    exact hW _ (Or.inr ((isEdge_disc false).mem u hu q))

end Characters

variable {S S₁ S' S₁' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [RiemannSurface S₁] [Nonempty S₁]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [TopologicalSpace S₁'] [ChartedSpace ℂ S₁'] [RiemannSurface S₁'] [Nonempty S₁'] {d d₁ n : ℕ}
  {e : OpenPartialHomeomorph S S'} {U A B : Set S'} {c : S'} {a b : Fin d → Circle → S}
  {a' b' : Fin n → Circle → S'} {a₁ b₁ : Fin d₁ → Circle → S₁}
  {a₁' b₁' : Fin (d₁ + 1) → Circle → S₁'} {h : S → S₁} {h' : S' → S₁'} {χ : ClassCharacter S d}
  {χ' : ClassCharacter S' n} {W : C(S₁, Circle)} {W' : C(S₁', Circle)} {ε : Gen a b → ℤˣ}
  {ε' : Gen a' b' → ℤˣ}

/-- **The absolute signs of discs with a crossing added**: up to the signs with which two
biholomorphisms carry the generators and to those of the last angles they are the signs of the
discs. -/
theorem sign_extendBorder_eq [NeZero d] (P : IsAppendedPair e U A B c a b a' b')
    (H : HasCarriedSigns h a b χ ε a₁ b₁ (classTwist W {a₁}))
    (H' : HasCarriedSigns h' a' b' χ' ε' a₁' b₁' (classTwist W' {a₁'})) (hab : b₁ ≠ a₁)
    (hab' : b₁' ≠ a₁') (hae : ∀ k t p, h p = a₁ k t → a₁' k.castSucc t = h' (e p))
    (hbe : ∀ k t p, h p = b₁ k t → b₁' k.castSucc t = h' (e p))
    (hA : range (a₁' (Fin.last d₁)) = h' '' A) (hB : range (b₁' (Fin.last d₁)) = h' '' B)
    (hWa : ∀ k t, W' (a₁' k.castSucc t) = W (a₁ k t))
    (hWb : ∀ k t, W' (b₁' k.castSucc t) = W (b₁ k t)) (hWc : W' (h' c) = 1)
    {F : SymmetricProductSpace S d → SymmetricProductSpace S' n}
    (hF : ∀ x, (∀ q ∈ points x, q ∈ e.source) → points (F x) = c ::ₘ (points x).map e)
    (hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexStructurePath (d := d) (SymmetricProductSpace S d)))
    (hI' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b'))
      (complexStructurePath (d := n) (SymmetricProductSpace S' n)))
    (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hx : Crosses a b) (ha' : IsSmoothFamily a')
    (hb' : IsSmoothFamily b') (hx' : Crosses a' b') {x y : Gen a b} {x' y' : Gen a' b'}
    (hxx : F x.1 = x'.1) (hyy : F y.1 = y'.1) {φ : Cls a b x y} {φ' : Cls a' b' x' y'}
    {κ : Fin d ↪ Fin n} {r : StripRep d (SymmetricProductSpace S d)}
    {r' : StripRep n (SymmetricProductSpace S' n)} {β : StripBorder d} (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (him : IsBorderImage F κ r r')
    (hs : IsSplitOff κ (r.operator (complexStructurePath _)) (r'.operator (complexStructurePath _)))
    (hβ : β.IsFraming (r.operator (complexStructurePath _)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hβ' : (extendBorder κ β).IsFraming (r'.operator (complexStructurePath _)) (stripSections n)
      (stripTargets n) (stripForms n)) {z v : Gen a₁' b₁'} (hz : Carries h' x'.1 z.1)
    (hv : Carries h' y'.1 v.1) :
    (discOrientation ha' hb' hx').sign φ' (complexStructurePath _) r' (extendBorder κ β) =
      (ε x * ε y * χ.disc φ * (ε' x' * ε' y' * χ'.disc φ') *
        (lastSign (crossingFrame a₁' b₁' z.1).1 * lastSign (crossingFrame a₁' b₁' v.1).1) : ℤˣ) *
        (discOrientation ha hb hx).sign φ (complexStructurePath _) r β := by
  obtain @⟨a₁, b₁, χ₁, τ, rfl, H₁, H₂, hα, hβ₁, hε⟩ := H
  obtain @⟨a₁', b₁', χ₁', τ', rfl, H₁', H₂', hα', hβ₁', hε'⟩ := H'
  have hi := FurtherProofs.ContactClass.intertwines_complexStructurePath
    (Transport.symMap (d := d) τ)
  have hi' := FurtherProofs.ContactClass.intertwines_complexStructurePath
    (Transport.symMap (d := d + 1) τ')
  have hI₁ := isTamedPath_of_intertwines_symMap hα.image_torus hβ₁.image_torus hi hI
  have hI₁' := isTamedPath_of_intertwines_symMap hα'.image_torus hβ₁'.image_torus hi' hI'
  have hr₁ := isOver_pushRep hα.image_torus hβ₁.image_torus rfl rfl hr
  have hr₁' := isOver_pushRep hα'.image_torus hβ₁'.image_torus rfl rfl hr'
  have e₁ := hε φ hI hI₁ hi r hr β hβ
  have e₂ := hε' φ' hI' hI₁' hi' r' hr' _ hβ'
  have hae' : ∀ k, a₁' k.castSucc = pushPiece τ τ' e ∘ a₁ k := fun k =>
    funext fun t => hae k t _ (τ.apply_symm_apply _)
  have hbe' : ∀ k, b₁' k.castSucc = pushPiece τ τ' e ∘ b₁ k := fun k =>
    funext fun t => hbe k t _ (τ.apply_symm_apply _)
  have hP := isAppendedPair_push P hα hβ₁ hae' hbe' hA hB
  have him₁ := isBorderImage_push (realDiffeomorph (Transport.symMap (d := d) τ))
    (realDiffeomorph (Transport.symMap (d := d + 1) τ')) him
  set F₁ := realDiffeomorph (Transport.symMap (d := d + 1) τ') ∘ F ∘
    (realDiffeomorph (Transport.symMap (d := d) τ)).symm with hF₁
  have hp : ∀ q, (∀ p ∈ points q, p ∈ (pushPiece τ τ' e).source) →
      points (F₁ q) = τ' c ::ₘ (points q).map (pushPiece τ τ' e) := fun q hq => by
    have h1 : points (SymmetricProductSpace.map τ.symm q) = (points q).map τ.symm :=
      SymmetricProductSpace.points_map _ _
    refine (SymmetricProductSpace.points_map τ' (F (SymmetricProductSpace.map τ.symm q))).trans ?_
    rw [hF _ fun p hp => by
      obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.1 (h1 ▸ hp)
      exact hq p' hp', h1, Multiset.map_cons, Multiset.map_map, Multiset.map_map]
    rfl
  have hg : ∀ {x : Gen a b} {x' : Gen a' b'}, F x.1 = x'.1 →
      F₁ (hα.gen hβ₁ x).1 = (hα'.gen hβ₁' x').1 := fun {x x'} hx =>
    congrArg (Transport.symMap (d := d + 1) τ')
      ((congrArg F ((Transport.symMap (d := d) τ).symm_apply_apply x.1)).trans hx)
  have hop := operator_pushRep hi r
  have hop' := operator_pushRep hi' r'
  have e₃ := SignedNecks.orientsImages_append hP H₂.1 H₂.2.1 H₂.2.2 H₂'.1 H₂'.2.1 H₂'.2.2 hae' hbe'
    hp hI₁ hI₁' (hα.gen hβ₁ x) (hα.gen hβ₁ y) (hα'.gen hβ₁' x') (hα'.gen hβ₁' y') (hg hxx) (hg hyy)
    (hα.cls hβ₁ x y φ) (hα'.cls hβ₁' x' y' φ') κ _ _ β hr₁ hr₁' him₁ (by rwa [hop, hop'])
    (by rwa [hop]) (by rwa [hop'])
  have hW : ∀ {γ : Fin d → Circle → S₁} {γ' : Fin (d + 1) → Circle → S₁'},
      (∀ k, γ' k.castSucc = pushPiece τ τ' e ∘ γ k) → (∀ k t, W' (γ' k.castSucc t) = W (γ k t)) →
      (∀ i, range (γ i) ⊆ (pushPiece τ τ' e).source) → ∀ z ∈ torus (range ∘ γ),
        ClassExistence.productMap W' (F₁ z) = ClassExistence.productMap W z := by
    rintro γ γ' h1 h2 h3 _ ⟨p, hp', rfl⟩
    have h4 : ∀ q ∈ points (SymmetricProductSpace.mk p), ∃ k t, γ k t = q := fun q hq => by
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
      exact ⟨k, hp' k⟩
    show ((points (F₁ (SymmetricProductSpace.mk p))).map W').prod =
      ((points (SymmetricProductSpace.mk p)).map W).prod
    rw [hp _ fun q hq => by
      obtain ⟨k, t, rfl⟩ := h4 q hq
      exact h3 k (mem_range_self t), Multiset.map_cons, Multiset.prod_cons, hWc, one_mul,
      Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun q hq => ?_)
    obtain ⟨k, t, rfl⟩ := h4 q hq
    exact (congrArg W' (congrFun (h1 k) t).symm).trans (h2 k t)
  have e₄ : (classTwist W' {a₁'}).disc (hα'.cls hβ₁' x' y' φ') =
      (classTwist W {a₁}).disc (hα.cls hβ₁ x y φ) :=
    disc_classTwist_of_isBorderImage hr₁ hr₁' him₁ (hg hxx) (hg hyy) (fun z hz => hz.elim
      (hW hae' hWa hP.lower_source z) (hW hbe' hWb hP.upper_source z)) hab hab'
  obtain rfl : z = hα'.gen hβ₁' x' :=
    Subtype.ext ((Conjugation.carries_iff_eq τ'.toHomeomorph _ _).1 hz).symm
  obtain rfl : v = hα'.gen hβ₁' y' :=
    Subtype.ext ((Conjugation.carries_iff_eq τ'.toHomeomorph _ _).1 hv).symm
  refine mul_left_cancel₀ (a := ((ε' x' * ε' y' * (χ'.disc φ' *
    (classTwist W' {a₁'}).disc (hα'.cls hβ₁' x' y' φ')) : ℤˣ) : ℤ)) (Units.ne_zero _) ?_
  refine e₂.symm.trans (e₃.trans ((congrArg (HMul.hMul ((lastSign (crossingFrame a₁' b₁'
    (F₁ (hα.gen hβ₁ x).1)).1 * lastSign (crossingFrame a₁' b₁' (F₁ (hα.gen hβ₁ y).1)).1 : ℤˣ) :
      ℤ)) e₁).trans ?_))
  refine (mul_assoc _ _ _).symm.trans (Eq.trans ?_ (mul_assoc _ _ _))
  rw [hg hxx, hg hyy, e₄, ← Units.val_mul, ← Units.val_mul]
  exact congrArg (fun u : ℤˣ => (u : ℤ) * _) ((by decide : ∀ l a b p q t : ℤˣ,
    l * (a * (p * t)) = b * (q * t) * (a * p * (b * q) * l)) _ _ _ _ _ _)

end RefinedNotions.SignedNaturality
