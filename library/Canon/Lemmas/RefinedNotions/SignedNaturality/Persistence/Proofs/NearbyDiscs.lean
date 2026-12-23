/-
Signed numbers of discs on nearby marked surfaces.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedNearby
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Discs
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NearbyDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.AbsolutePersistence
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.AvoidingSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.CarriedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.MarkedFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Nearby
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyDiscs

/-!
# Signed numbers of discs on nearby surfaces

Let a path at the time zero of a smooth curve of marked surfaces be regular in low index between
the generators of a closed set with an antichain of domains.  Then all paths near it at nearby times
have the same signed numbers of discs that avoid the basepoint, for the absolute orientations and
for characters that agree on corresponding classes.

## Main results

* `FurtherProofs.FloerNaturality.NearbyMulti.eventually_keepsSigns`: the signs of the discs of one
  class.
* `FurtherProofs.FloerNaturality.NearbyMulti.exists_nhds_signed_discs`: the signed numbers.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality RefinedNotions.SignedNaturality
open FarFloer.Signs (eventually_isTamedPath_pullbackPath isTamedPath_of_isPath)
open FloerAnalysis.Degeneration (Cls Disc Orbits)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {n : ℕ} (D : MultiDiagram n) {i j : Fin n} (hij : i ≠ j)

/-- The absolute orientations of the discs of two families of a multi-diagram. -/
abbrev pairOrientation :
    CoherentOrientation {J : D.PathOn | IsTamedPath (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) J} (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) :=
  discOrientation (isSmoothFamily_curve D i) (isSmoothFamily_curve D j) (D.transverse i j hij)

variable {D}

/-- The signed number of discs as a sum over the classes. -/
theorem discs_twist_eq_finsum (χ : ClassCharacter D.Surface D.d) (m : Fin D.k) (P : D.PathOn)
    (x y : D.Generator i j) [Finite {t : Disc (D.curve i) (D.curve j) P x y //
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1 0}] :
    ((absoluteRule D.Surface D.d).twist χ).discs m P x y =
      ∑ᶠ (φ : Cls (D.curve i) (D.curve j) x y)
        (_ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
          IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) φ 0),
        χ.disc φ * ∑ᶠ O ∈ Orbits (D.curve i) (D.curve j) P φ,
          (pairOrientation D hij).diskSign (x := x) (y := y) P φ O := by
  refine Eq.trans ?_ (levelCount_eq_finsum
    (fun φ O => (pairOrientation D hij).diskSign (x := x) (y := y) P φ O) (fun φ => (χ.disc φ : ℤ))
    (fun φ => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) φ) 0)
  refine finsum_congr fun t => congrArg (_ * ·) ?_
  exact dif_pos ⟨isSmoothFamily_curve D i, isSmoothFamily_curve D j, D.transverse i j hij⟩

end RefinedNotions.SignedNaturality

namespace FurtherProofs.FloerNaturality.NearbyMulti

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c)

/-- Near the time zero all paths of the data, carried back, are tamed. -/
theorem eventually_isTamedPath (hij : i ≠ j) : ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (T.time a)),
    IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData (c (T.time a)) Δ).nearDiagonal
      (markedMultiData (c (T.time a)) Δ).metric P →
    IsTamedPath (torus (range ∘ (markedMulti M (c 0)).curve i))
      (torus (range ∘ (markedMulti M (c 0)).curve j)) (pullbackPath (T.map a) P) := by
  have : CompactSpace (c 0).Carrier := (markedMulti M (c 0)).isOfType.compactSpace
  let A₀ := (markedMultiData (c 0) Δ).pairData i j hij
  obtain ⟨-, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A₀.exists_isNearlySymmetric
  have hs := isSmoothFamily_curve (markedMulti M (c 0))
  filter_upwards [eventually_isTamedPath_pullbackPath T.isTrivialisedFamily T.support_subset hdiag
    (T.areMovingFamilies injective_id).pullback_eq hg
    A₀.toNearlySymmetricData.isPath_complexStructurePath (hs i).1 (hs j).1 (hs i).2 (hs j).2 hVT]
    with a ha P hP
  exact ha P (T.image_nearDiagonal a ▸ hP)

/-- At the parameter `a` the discs of the class `φ` have the signs of their images, for all paths of
the data. -/
def KeepsSigns (hij : i ≠ j) (a : ℝ) {x y : M.Generator i j}
    (φ : Cls ((markedMulti M (c 0)).curve i) ((markedMulti M (c 0)).curve j)
      (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y)) : Prop :=
  ∀ P : MarkedPath (c (T.time a)), IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData (c (T.time a)) Δ).nearDiagonal (markedMultiData (c (T.time a)) Δ).metric P →
    ∀ O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace (c 0).Carrier M.d),
      (pairOrientation (markedMulti M (c (T.time a))) hij).diskSign
          (x := markedPoint M (c (T.time a)) i j x) (y := markedPoint M (c (T.time a)) i j y) P
          (T.imageClass a φ) (compEquiv (T.map a) '' O) =
        (pairOrientation (markedMulti M (c 0)) hij).diskSign (x := markedPoint M (c 0) i j x)
          (y := markedPoint M (c 0) i j y) (pullbackPath (T.map a) P) φ O

/-- **The discs of one class keep their signs** on nearby surfaces. -/
theorem eventually_keepsSigns (hij : i ≠ j) {x y : M.Generator i j}
    (φ : Cls ((markedMulti M (c 0)).curve i) ((markedMulti M (c 0)).curve j)
      (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y)) :
    ∀ᶠ a in 𝓝 0, T.KeepsSigns hij a φ := by
  have he : Injective ![i, j] := by
    rintro k l h
    fin_cases k <;> fin_cases l <;> simp_all
  have H := T.areMovingFamilies he
  have h01 : (0 : Fin 2) < 1 := by decide
  have hc (a : ℝ) := ((markedMultiData (c (T.time a)) Δ).pairData i j
    hij).toNearlySymmetricData.isPath_complexStructurePath
  filter_upwards [H.eventually_orientationSign_eq h01 ((T.eventually_isTamedPath hij).mono
    fun a ha => ha _ (hc a)) (fun a => isTamedPath_of_isPath (hc a))
    (markedPoint M (c 0) i j x).2 (markedPoint M (c 0) i j y).2 φ, T.eventually_isTamedPath hij]
    with a ⟨q, b, hq, hb, e⟩ ht P hP O
  refine diskSign_discOrientation_pullbackPath ((markedMultiData (c (T.time a)) Δ).pairData i j hij)
    _ _ _ _ _ _ (T.image_torus a i) (T.image_torus a j) ht (T.map_markedPoint a i j x)
    (T.map_markedPoint a i j y) hq hb ?_ hP O
  rw [T.map_markedPoint, T.map_markedPoint] at e
  refine (sign_discOrientation _ _ _ ((H.areCrossing' a).frame 0) ((H.areCrossing' a).frame 1)
    ⟨1, h01, rfl⟩ ⟨0, h01, rfl⟩ (FarFloer.Sutured.isOver_pushRep (T.image_torus a i)
      (T.image_torus a j) (T.map_markedPoint a i j x) (T.map_markedPoint a i j y) hq)
      (isTamedPath_of_isPath (hc a)) b).trans (e.trans ?_)
  exact (sign_discOrientation _ _ _ (H.areCrossing.frame 0) (H.areCrossing.frame 1)
    ⟨1, h01, rfl⟩ ⟨0, h01, rfl⟩ hq (ht _ (hc a)) b).symm

/-- **Neighbourhoods of a path.**  What holds eventually for all nearby paths over nearby surfaces
holds near the path. -/
theorem exists_nhds_of_isNearbyPaths (hij : i ≠ j) {P₀ : MarkedPath (c 0)}
    (hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric P₀) {Q : ∀ a, MarkedPath (c (T.time a)) → Prop}
    (hQ : ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {τ : ι → ℝ}
      {P : ∀ i, MarkedPath (c (T.time (τ i)))},
      (∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (T.time (τ i))) Δ).nearDiagonal
        (markedMultiData (c (T.time (τ i))) Δ).metric (P i)) →
      IsNearbyPaths ((markedMultiData (c 0) Δ).pairData i j hij) T.map τ
        (fun i => pullbackPath (T.map (τ i)) (P i)) 0 P₀ l → ∀ᶠ i in l, Q (τ i) (P i)) :
    ∃ O ∈ 𝓝 P₀, ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (T.time a)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (T.time a)) Δ).nearDiagonal
        (markedMultiData (c (T.time a)) Δ).metric P → pullbackPath (T.map a) P ∈ O → Q a P := by
  have : CompactSpace (c 0).Carrier := (markedMulti M (c 0)).isOfType.compactSpace
  let ι := {q : Σ a, MarkedPath (c (T.time a)) // IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (markedMultiData (c (T.time q.1)) Δ).nearDiagonal
    (markedMultiData (c (T.time q.1)) Δ).metric q.2}
  have hcount := isCountablyGenerated_nhdsWithin hP₀.1
  let l : Filter ι := comap (fun q : ι => (q.1.1, pullbackPath (T.map q.1.1) q.1.2))
    (𝓝 0 ×ˢ 𝓝[{K | IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ) K}] P₀)
  have hac (q : ι) : IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ) (pullbackPath (T.map q.1.1) q.1.2) :=
    (isAlmostComplexPath_iff (intertwines_pullbackPath (T.map q.1.1) _)).1 q.2.1
  have H : IsNearbyPaths ((markedMultiData (c 0) Δ).pairData i j hij) T.map (fun q : ι => q.1.1)
      (fun q : ι => pullbackPath (T.map q.1.1) q.1.2) 0 P₀ l :=
    .of_eq_pullback T.isTrivialisedFamily T.support_subset hP₀ (tendsto_fst.comp tendsto_comap)
      ((tendsto_snd.comp tendsto_comap).mono_right nhdsWithin_le_nhds) (Eventually.of_forall hac)
      (Eventually.of_forall fun q r hr x hx => T.pullbackPath_of_mem q.2 hr hx)
  obtain ⟨u, hu, hsub⟩ := mem_comap.1 (hQ (fun q : ι => q.2) H)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hu
  obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  refine ⟨O, hO, ?_⟩
  filter_upwards [hU] with a ha P hP hPO
  exact @hsub ⟨⟨a, P⟩, hP⟩ (hUV ⟨ha, hOV ⟨hPO, hac ⟨⟨a, P⟩, hP⟩⟩⟩)

/-- **Signed numbers of discs persist** for all paths near one that is regular in low index, for the
absolute orientations twisted by characters that agree on corresponding classes. -/
theorem exists_nhds_signed_discs (hij : i ≠ j) (hk : M.k = 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {G : Set (M.Generator i j)} {P₀ : MarkedPath (c 0)}
    (hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric P₀)
    (hG : ∀ x ∈ G, ∀ y : M.Generator i j, Nonempty (M.DiscClass x y) → y ∈ G)
    (hanti : FlavourLevels.HasDomainAntichain (M.pair i j hij) G)
    (hlow : IsLowRegular (D := (markedMulti M (c 0)).pair i j hij) p (markedPoint M (c 0) i j '' G)
      P₀) :
    ∃ O ∈ 𝓝 P₀, ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (T.time a)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (T.time a)) Δ).nearDiagonal
        (markedMultiData (c (T.time a)) Δ).metric P → pullbackPath (T.map a) P ∈ O →
      ∀ (χ₀ : ClassCharacter (c 0).Carrier M.d) (χ : ClassCharacter (c (T.time a)).Carrier M.d),
        ∀ x ∈ G, ∀ y ∈ G, (∀ φ, χ.disc (x := markedPoint M _ i j x) (x' := markedPoint M _ i j y)
          (T.imageClass a φ) = χ₀.disc φ) → ∀ m : Fin M.k,
        ((absoluteRule _ _).twist χ).discs (D := markedMulti M (c (T.time a))) m P
            (markedPoint M _ i j x) (markedPoint M _ i j y) =
          ((absoluteRule _ _).twist χ₀).discs (D := markedMulti M (c 0)) m P₀
            (markedPoint M _ i j x) (markedPoint M _ i j y) := by
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  let m : Fin M.k := ⟨0, hk ▸ zero_lt_one⟩
  let α := (markedMulti M (c 0)).curve i
  let β := (markedMulti M (c 0)).curve j
  have hS := isClassClosed_marked (D := M.pair i j hij) (c 0) hG
  have hanti' := FurtherProofs.ContactClass.hasDomainAntichain_marked (D := M.pair i j hij) (c 0)
    hanti
  obtain ⟨q, w, hw⟩ := ((markedMultiData (c 0) Δ).pairData i j hij).exists_range_eq_marked
  have hfin₀ {x y : M.Generator i j} (hx : x ∈ G) (hy : y ∈ G) :
      Finite {t : Disc α β P₀ (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y) //
        IsClassMultiplicity (range ∘ α) (range ∘ β) ((markedMulti M (c 0)).w m) t.1.1 0} :=
    hlow.finite_levelDisc hp hp' hP₀ hk hS hw hanti' m (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy) 0
  -- the signs of the discs of finitely many classes
  have := (M.pair i j hij).finite_generator
  have hsign : ∀ᶠ a in 𝓝 0, ∀ x y : M.Generator i j, x ∈ G → y ∈ G →
      ∀ φ : Cls α β (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y),
        IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
        IsClassMultiplicity (range ∘ α) (range ∘ β) ((markedMulti M (c 0)).w m) φ 0 →
        (Orbits α β P₀ φ).Nonempty → T.KeepsSigns hij a φ := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases hxy : x ∈ G ∧ y ∈ G
    · have := hfin₀ hxy.1 hxy.2
      filter_upwards [eventually_all.2 fun t : {t : Disc α β P₀ (markedPoint M (c 0) i j x)
        (markedPoint M (c 0) i j y) // IsClassMultiplicity (range ∘ α) (range ∘ β)
          ((markedMulti M (c 0)).w m) t.1.1 0} => T.eventually_keepsSigns hij t.1.1.1]
        with a ha _ _ φ hφ hm ⟨O, hO⟩
      exact ha ⟨⟨⟨φ, hφ⟩, O, hO⟩, hm⟩
    · exact Eventually.of_forall fun a hx hy => absurd ⟨hx, hy⟩ hxy
  -- the signed numbers in one class, for the paths carried back
  obtain ⟨O₁, hO₁, h₁⟩ := T.exists_nhds_of_isNearbyPaths hij hP₀ (Q := fun a P =>
      ∀ x ∈ markedPoint M (c 0) i j '' G, ∀ (y : (markedMulti M (c 0)).Generator i j)
        (φ : Cls α β x y), IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
        IsClassMultiplicity (range ∘ α) (range ∘ β) ((markedMulti M (c 0)).w m) φ 0 →
        (Orbits α β (pullbackPath (T.map a) P) φ).Finite ∧
        ((Orbits α β (pullbackPath (T.map a) P) φ).Nonempty → (Orbits α β P₀ φ).Nonempty) ∧
          ∑ᶠ O ∈ Orbits α β (pullbackPath (T.map a) P) φ,
            (pairOrientation (markedMulti M (c 0)) hij).diskSign (x := x) (y := y)
              (pullbackPath (T.map a) P) φ O =
          ∑ᶠ O ∈ Orbits α β P₀ φ,
            (pairOrientation (markedMulti M (c 0)) hij).diskSign (x := x) (y := y) P₀ φ O)
    fun hP H => by
      filter_upwards [eventually_finsum_diskSign_eq_of_avoiding H T.isTrivialisedFamily
        T.support_subset hP₀ hk hp hp' hS hlow m hanti' ((H.tendsto_param.eventually
          (T.eventually_isTamedPath hij)).mono fun i hi => hi _ (hP i))] with i h x hx y φ hφ hm
      obtain ⟨h1, h2, h3⟩ := h x hx y φ hφ hm
      exact ⟨h1, h2, h3 _⟩
  refine ⟨O₁, hO₁, ?_⟩
  filter_upwards [h₁, hsign] with a h₁ hs P hP hPO χ₀ χ x hx y hy hχ m'
  obtain rfl := Subsingleton.elim m m'
  have h₁ := h₁ P hP hPO _ (mem_image_of_mem _ hx) (markedPoint M (c 0) i j y)
  have hinj {φ : Cls α β (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y)} :
      InjOn (fun O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace (c 0).Carrier M.d) =>
      compEquiv (T.map a) '' O) (Orbits α β (pullbackPath (T.map a) P) φ) :=
    (Set.image_injective.2 (compEquiv (T.map a)).injective).injOn
  have hf₀ := hfin₀ hx hy
  have hf : Finite {t : Disc ((markedMulti M (c (T.time a))).curve i)
      ((markedMulti M (c (T.time a))).curve j) P (markedPoint M _ i j x) (markedPoint M _ i j y) //
      IsClassMultiplicity (range ∘ (markedMulti M (c (T.time a))).curve i)
        (range ∘ (markedMulti M (c (T.time a))).curve j) ((markedMulti M (c (T.time a))).w m) t.1.1
          0} := by
    refine finite_disc_of_kind (Q := fun ψ => IsClassMultiplicity
      (range ∘ (markedMulti M (c (T.time a))).curve i)
      (range ∘ (markedMulti M (c (T.time a))).curve j) ((markedMulti M (c (T.time a))).w m) ψ 0)
      (((finite_range fun t : {t : Disc α β P₀ (markedPoint M (c 0) i j x)
      (markedPoint M (c 0) i j y) // IsClassMultiplicity (range ∘ α) (range ∘ β)
        ((markedMulti M (c 0)).w m) t.1.1 0} => t.1.1.1).image (T.imageClass a)).subset ?_) ?_
    · rintro ψ ⟨h1, h2, h3⟩
      obtain ⟨φ, rfl⟩ := (T.imageClass a).surjective ψ
      rw [T.isMaslovIndex_imageClass_iff a φ hij] at h1
      rw [T.isClassMultiplicity_imageClass_iff a φ hij] at h2
      rw [T.orbits_imageClass, image_nonempty] at h3
      obtain ⟨O, hO⟩ := (h₁ φ h1 h2).2.1 h3
      exact ⟨φ, ⟨⟨⟨⟨φ, h1⟩, O, hO⟩, h2⟩, rfl⟩, rfl⟩
    · intro ψ h1 h2
      obtain ⟨φ, rfl⟩ := (T.imageClass a).surjective ψ
      rw [T.isMaslovIndex_imageClass_iff a φ hij] at h1
      rw [T.isClassMultiplicity_imageClass_iff a φ hij] at h2
      exact T.orbits_imageClass a φ P ▸ (h₁ φ h1 h2).1.image _
  refine (discs_twist_eq_finsum (D := markedMulti M (c (T.time a))) hij χ m P _ _).trans
    (Eq.trans ?_ (discs_twist_eq_finsum (D := markedMulti M (c 0)) hij χ₀ m P₀ _ _).symm)
  refine (finsum_comp_equiv (T.imageClass a)).symm.trans (finsum_congr fun φ => ?_)
  refine finsum_congr_Prop (propext (and_congr (T.isMaslovIndex_imageClass_iff a φ hij 1)
    (T.isClassMultiplicity_imageClass_iff a φ hij m 0))) fun hφ => ?_
  obtain ⟨-, hne, hsum⟩ := h₁ φ hφ.1 hφ.2
  refine congrArg₂ (· * ·) (congrArg _ (hχ φ)) ((finsum_mem_congr (T.orbits_imageClass a φ P)
    fun _ _ => rfl).trans ((finsum_mem_image hinj).trans (Eq.trans ?_ hsum)))
  exact finsum_mem_congr rfl fun O hO => hs x y hx hy φ hφ.1 hφ.2 (hne ⟨O, hO⟩) P hP O

end FurtherProofs.FloerNaturality.NearbyMulti
