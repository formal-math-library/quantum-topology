/-
The homomorphism from the symmetric mapping class group to that of the marked sphere.
-/
import Canon.Lemmas.Surface.BirmanHilden.Descent
import Canon.Lemmas.Surface.BirmanHilden.Orientation
import Canon.Lemmas.Surface.SymmetricMappingClass
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.SymmetricMappingClass

/-!
# The symmetric mapping class group and the marked sphere

Let the orbits of an involution `ι` of a closed oriented surface be the fibres of a double
covering of the sphere branched at an odd number `n ≥ 5` of numbers and `∞`.  Then, for every map
of the surface onto the unit sphere with these fibres, descending symmetric homeomorphisms gives
a surjection from the symmetric mapping class group with kernel the two classes `1` and `[ι]`.

## Main results

* `Surface.BirmanHilden.mk_eq_one_of_descend`: the descended class depends only on the class.
* `Surface.BirmanHilden.exists_centralizer_lift`: every marked map of the sphere lifts.
* `Surface.BirmanHilden.exists_symmetricMod_hom`: the homomorphism.
-/

open scoped Manifold
open OnePoint Set Topology
open Homeomorph (IsotopicThrough)
open Braid.SphereMotion (markedGroup)

noncomputable section

namespace Surface.BirmanHilden

/-- The unit sphere of `ℝ³`. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ((⊤ : ℕ∞) : WithTop ℕ∞) S] {o : Manifold.Orientation (𝓡 2) S} {n : ℕ}
  {ι : homeoGroup o (∅ : Set S)} {q₀ : S → OnePoint ℂ} {q : C(S, S2)}

/-- A sphere map with the same fibres is the covering in a coordinate, which carries the images of
the fixed points to the marked points. -/
theorem exists_coordinate [CompactSpace S] (hq₀ : IsBranchedOver n q₀)
    (hι : ∀ x, q₀ ((ι : S ≃ₜ S) x) = q₀ x) (hne : ((ι : S ≃ₜ S) : S → S) ≠ id)
    (hfib₀ : ∀ x y, q₀ x = q₀ y ↔ y = x ∨ y = (ι : S ≃ₜ S) x)
    (hs : Function.Surjective q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = (ι : S ≃ₜ S) x) :
    ∃ e : S2 ≃ₜ OnePoint ℂ, (∀ x, e (q x) = q₀ x) ∧
      e '' (q '' Function.fixedPoints (ι : S ≃ₜ S)) = branchSet n := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres q.continuous hq₀.continuous_fun hs hq₀.surjective
    fun x y => (hfib x y).trans (hfib₀ x y).symm
  have hfix := hq₀.deck_apply_eq_self_iff (ι : S ≃ₜ S).continuous hι hne
  refine ⟨e, he, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [he]
    exact (hfix x).1 hx
  · intro hz
    obtain ⟨x, rfl⟩ := hq₀.surjective z
    exact ⟨q x, ⟨x, (hfix x).2 hz, rfl⟩, he x⟩

variable {P : Set S2} {e : S2 ≃ₜ OnePoint ℂ}

/-- Preserving the marked set, read in the coordinate. -/
theorem preserves_iff (heP : e '' P = branchSet n) (h : S2 ≃ₜ S2) :
    h '' P = P ↔ (e.symm.trans (h.trans e)) '' branchSet n = branchSet n := by
  have h1 : (e.symm.trans (h.trans e)) '' branchSet n = e '' (h '' P) := by
    rw [← heP, image_image, image_image]
    exact image_congr fun x _ => by simp
  rw [h1, ← heP]
  exact (e.injective.image_injective.eq_iff).symm

/-- The group of the marked sphere, read in the coordinate. -/
theorem mem_sphereGroup_iff (heP : e '' P = branchSet n) (h : S2 ≃ₜ S2) :
    h ∈ homeoGroup (Manifold.sphereOrientation 2) P ↔
      (e.symm.trans (h.trans e)).IsotopicB (Homeomorph.refl _) ∧
        e.symm.trans (h.trans e) ∈ markedGroup n :=
  (mem_homeoGroup_iff (J := 𝓡 2)).trans
    (and_congr (sphereOrientation_homeomorphPreserves_iff e h) (preserves_iff heP h))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ((⊤ : ℕ∞) : WithTop ℕ∞) S] in
/-- A descended map, read in the coordinate. -/
theorem apply_eq_coordinate (he : ∀ x, e (q x) = q₀ x) {f : S ≃ₜ S} {h : S2 ≃ₜ S2}
    (hh : ∀ x, h (q x) = q (f x)) (x : S) :
    q₀ (f x) = (e.symm.trans (h.trans e)) (q₀ x) := by
  rw [← he x, ← he (f x)]
  simp [hh]

/-- A symmetric member of the group descends to one of the group of the marked sphere. -/
theorem exists_mem_descend [CompactSpace S] [ConnectedSpace S] (hq₀ : IsBranchedOver n q₀)
    (hs : Function.Surjective q) (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = (ι : S ≃ₜ S) x)
    (he : ∀ x, e (q x) = q₀ x) (heP : e '' P = branchSet n) {f : homeoGroup o (∅ : Set S)}
    (hf : f ∈ Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S)))) :
    ∃ h : homeoGroup (Manifold.sphereOrientation 2) P,
      ∀ x, (h : S2 ≃ₜ S2) (q x) = q ((f : S ≃ₜ S) x) := by
  have hc : f * ι = ι * f := Subgroup.mem_centralizer_singleton_iff.1 hf
  obtain ⟨g, hg⟩ := exists_descend q.continuous hs hfib (f : S ≃ₜ S)
    fun x => DFunLike.congr_fun (congrArg Subtype.val hc) x
  have hover := apply_eq_coordinate he (f := (f : S ≃ₜ S)) hg
  exact ⟨⟨g, (mem_sphereGroup_iff heP g).2 ⟨(hq₀.isotopicB_refl_iff o _ _ hover).2 f.2.1,
    hq₀.image_branchSet _ _ hover⟩⟩, hg⟩

/-- Every member of the group of the marked sphere lifts to a symmetric one. -/
theorem exists_centralizer_lift [ConnectedSpace S] [LocallyPathConnectedSpace S] (hn : 1 ≤ n)
    (hq₀ : IsBranchedOver n q₀) (hι : ∀ x, q₀ ((ι : S ≃ₜ S) x) = q₀ x)
    (hne : ((ι : S ≃ₜ S) : S → S) ≠ id) (he : ∀ x, e (q x) = q₀ x)
    (heP : e '' P = branchSet n) (h : homeoGroup (Manifold.sphereOrientation 2) P) :
    ∃ f ∈ Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))),
      ∀ x, (h : S2 ≃ₜ S2) (q x) = q ((f : S ≃ₜ S) x) := by
  obtain ⟨hg, hgP⟩ := (mem_sphereGroup_iff heP (h : S2 ≃ₜ S2)).1 h.2
  obtain ⟨a, -, -, ha, -⟩ := exists_fiber hq₀
  obtain ⟨a', ha'⟩ := hq₀.surjective ((e.symm.trans ((h : S2 ≃ₜ S2).trans e)) (q₀ a))
  obtain ⟨f, hf, -⟩ := exists_lift hn hq₀ hgP ha ha'
  refine ⟨⟨f, mem_homeoGroup_iff.2 ⟨(hq₀.isotopicB_refl_iff o f _ hf).1 hg, image_empty _⟩⟩,
    Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (Homeomorph.ext fun x =>
      hq₀.deck_comm (ι : S ≃ₜ S).continuous hι hne f _ hf x)), fun x => ?_⟩
  apply e.injective
  show e ((h : S2 ≃ₜ S2) (q x)) = e (q (f x))
  rw [he (f x), hf, ← he x]
  simp

/-- **Well-definedness.**  A symmetric map isotopic to the identity descends to one isotopic to
the identity on the marked sphere. -/
theorem mk_eq_one_of_descend [T2Space S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (hn : 5 ≤ n) (hodd : Odd n) (hq₀ : IsBranchedOver n q₀) (he : ∀ x, e (q x) = q₀ x)
    (heP : e '' P = branchSet n) {f : homeoGroup o (∅ : Set S)}
    {h : homeoGroup (Manifold.sphereOrientation 2) P}
    (hh : ∀ x, (h : S2 ≃ₜ S2) (q x) = q ((f : S ≃ₜ S) x))
    (hf : (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = 1) :
    (QuotientGroup.mk h : HomeoMod (Manifold.sphereOrientation 2) P) = 1 := by
  have h2 : IsotopicThrough (homeoGroup o (∅ : Set S)) (f : S ≃ₜ S) 1 :=
    (QuotientGroup.eq_one_iff _).1 hf
  have h3 := isotopicThrough_one_of_symmetric (J := 𝓡 2) hn hodd hq₀ o
    (apply_eq_coordinate he hh) ((mem_sphereGroup_iff heP _).1 h.2).1 (h2.mono_group le_top)
  have h4 := h3.conj_homeomorph (G' := Homeomorph.preserving P) e.symm fun k hk =>
    (preserves_iff heP _).2 (by
      rw [show e.symm.trans ((e.symm.symm.trans (k.trans e.symm)).trans e) = k from
        Homeomorph.ext fun x => by simp]
      exact hk)
  rw [show e.symm.symm.trans ((e.symm.trans ((h : S2 ≃ₜ S2).trans e)).trans e.symm) =
      (h : S2 ≃ₜ S2) from Homeomorph.ext fun x => by simp,
    show e.symm.symm.trans ((1 : OnePoint ℂ ≃ₜ OnePoint ℂ).trans e.symm) = 1 from
      Homeomorph.ext fun x => by simp] at h4
  exact (QuotientGroup.eq_one_iff _).2 (isotopicThrough_homeoGroup_of_preserving (J := 𝓡 2) h4)

/-- **The kernel.**  A symmetric map that descends to one isotopic to the identity has the class
`1` or `[ι]`. -/
theorem mk_mem_zpowers_of_descend [T2Space S] [LocallyPathConnectedSpace S] (hn : 1 ≤ n)
    (hq₀ : IsBranchedOver n q₀) (hι : ∀ x, q₀ ((ι : S ≃ₜ S) x) = q₀ x)
    (hne : ((ι : S ≃ₜ S) : S → S) ≠ id) (he : ∀ x, e (q x) = q₀ x)
    (heP : e '' P = branchSet n) {f : homeoGroup o (∅ : Set S)}
    {h : homeoGroup (Manifold.sphereOrientation 2) P}
    (hh : ∀ x, (h : S2 ≃ₜ S2) (q x) = q ((f : S ≃ₜ S) x))
    (hh1 : (QuotientGroup.mk h : HomeoMod (Manifold.sphereOrientation 2) P) = 1) :
    (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) ∈
      Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S)) := by
  have h2 : IsotopicThrough (homeoGroup (Manifold.sphereOrientation 2) P) (h : S2 ≃ₜ S2) 1 :=
    (QuotientGroup.eq_one_iff _).1 hh1
  have h3 := h2.conj_homeomorph (G' := markedGroup n) e
    fun k hk => ((mem_sphereGroup_iff heP k).1 hk).2
  rw [show e.symm.trans ((1 : S2 ≃ₜ S2).trans e) = 1 from Homeomorph.ext fun x => by simp] at h3
  rcases isotopicThrough_one_or_deck hn hq₀ hι hne (apply_eq_coordinate he hh) h3 with h4 | h4
  · have h5 : (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (isotopicThrough_homeoGroup_of_top h4)
    rw [h5]
    exact one_mem _
  · have h5 : (QuotientGroup.mk (ι * f) : HomeoMod o (∅ : Set S)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (isotopicThrough_homeoGroup_of_top h4)
    rw [QuotientGroup.mk_mul, mul_eq_one_iff_inv_eq] at h5
    rw [← h5]
    exact inv_mem (Subgroup.mem_zpowers _)

/-- The classes of the symmetric members form the symmetric mapping class group, and the classes
of the descended members are determined by a map that is onto. -/
theorem exists_hom_of_centralizer {Q X : Type*} [Group Q] {p : S → X}
    (hp : ∀ x y, p x = p y ↔ y = x ∨ y = (ι : S ≃ₜ S) x)
    (ψ : Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))) →* Q)
    (hker : ∀ f, (QuotientGroup.mk f.1 : HomeoMod o (∅ : Set S)) = 1 → ψ f = 1) :
    ∃ Φ : symmetricMod o ∅ p →* Q,
      (∀ f : Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))),
        ∀ hf : (QuotientGroup.mk f.1 : HomeoMod o (∅ : Set S)) ∈ symmetricMod o ∅ p,
          Φ ⟨QuotientGroup.mk f.1, hf⟩ = ψ f) ∧
      ∀ c : symmetricMod o ∅ p,
        ∃ f : Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))),
          (c : HomeoMod o (∅ : Set S)) = QuotientGroup.mk f.1 ∧ Φ c = ψ f := by
  let π : Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))) →* symmetricMod o ∅ p :=
    ((QuotientGroup.mk' _).comp (Subgroup.subtype _)).codRestrict (symmetricMod o ∅ p) fun f =>
      Subgroup.mem_map_of_mem _ ((fibrePreserving_eq_centralizer hp).ge f.2)
  have hπ : Function.Surjective π := by
    rintro ⟨c, f, hf, rfl⟩
    exact ⟨⟨f, (fibrePreserving_eq_centralizer hp).le hf⟩, rfl⟩
  have hle : π.ker ≤ ψ.ker := fun f hf => hker f (congrArg Subtype.val hf)
  refine ⟨π.liftOfSurjective hπ ⟨ψ, hle⟩,
    fun f _ => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ f, fun c => ?_⟩
  obtain ⟨f, rfl⟩ := hπ c
  exact ⟨f, rfl, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩

/-- **The theorem of Birman and Hilden**, given the branched covering. -/
theorem exists_symmetricMod_hom [T2Space S] [CompactSpace S] [ConnectedSpace S] (hn : 5 ≤ n)
    (hodd : Odd n) (hq₀ : IsBranchedOver n q₀)
    (hfib₀ : ∀ x y, q₀ x = q₀ y ↔ y = x ∨ y = (ι : S ≃ₜ S) x)
    (hs : Function.Surjective q) (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = (ι : S ≃ₜ S) x) :
    (q '' Function.fixedPoints (ι : S ≃ₜ S)).ncard = n + 1 ∧
      ∃ Φ : symmetricMod o ∅ q →*
          HomeoMod (Manifold.sphereOrientation 2) (q '' Function.fixedPoints (ι : S ≃ₜ S)),
        (∀ (f : homeoGroup o (∅ : Set S))
            (hf : (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) ∈ symmetricMod o ∅ q),
            Commute f ι → ∃ h : homeoGroup (Manifold.sphereOrientation 2)
                (q '' Function.fixedPoints (ι : S ≃ₜ S)),
              (∀ x, (h : S2 ≃ₜ S2) (q x) = q ((f : S ≃ₜ S) x)) ∧
                Φ ⟨QuotientGroup.mk f, hf⟩ = QuotientGroup.mk h) ∧
          Function.Surjective Φ ∧
          Φ.ker.map (symmetricMod o ∅ q).subtype =
            Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S)) ∧
          orderOf (QuotientGroup.mk ι : HomeoMod o (∅ : Set S)) = 2 ∧
          ∃ _ : ((Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S))).subgroupOf
              (symmetricMod o ∅ q)).Normal,
            Nonempty ((symmetricMod o ∅ q ⧸
                (Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S))).subgroupOf
                  (symmetricMod o ∅ q)) ≃*
              HomeoMod (Manifold.sphereOrientation 2)
                (q '' Function.fixedPoints (ι : S ≃ₜ S))) := by
  have := ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin 2)) (M := S)
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hι : ∀ x, q₀ ((ι : S ≃ₜ S) x) = q₀ x := fun x => ((hfib₀ _ _).2 (Or.inr rfl)).symm
  have hne : ((ι : S ≃ₜ S) : S → S) ≠ id := fun h => by
    obtain ⟨u, v, huv, hu, hv, -⟩ := hq₀.exists_pair (basePoint n).2
    rcases (hfib₀ u v).1 (hu.trans hv.symm) with h1 | h1
    · exact huv h1.symm
    · exact huv ((congrFun h u).symm.trans h1.symm)
  obtain ⟨e, he, heP⟩ := exists_coordinate hq₀ hι hne hfib₀ hs hfib
  choose D hD using fun f : Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))) =>
    exists_mem_descend hq₀ hs hfib he heP f.2
  have huniq : ∀ h f, (∀ x, (h : homeoGroup (Manifold.sphereOrientation 2)
      (q '' Function.fixedPoints (ι : S ≃ₜ S))).1 (q x) = q (f.1.1 x)) → h = D f :=
    fun h f hf => Subtype.ext (Homeomorph.ext fun z => by
      obtain ⟨x, rfl⟩ := hs z
      rw [hf, hD])
  let Dhom := MonoidHom.mk' D fun f f' => (huniq (D f * D f') (f * f') fun x => by
    show (D f : S2 ≃ₜ S2) ((D f' : S2 ≃ₜ S2) (q x)) = _
    rw [hD, hD]
    rfl).symm
  have hι2 : ι * ι = 1 := Subtype.ext (Homeomorph.ext fun x =>
    hq₀.deck_deck (ι : S ≃ₜ S).continuous hι hne x)
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_hom_of_centralizer hfib
    ((QuotientGroup.mk' (Homeomorph.isotopicToOne _)).comp Dhom)
    fun f hf => mk_eq_one_of_descend hn hodd hq₀ he heP (hD f) hf
  have hsurj : Function.Surjective Φ := fun c => by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨f, hf, hfq⟩ := exists_centralizer_lift (by omega) hq₀ hι hne he heP h
    exact ⟨⟨_, Subgroup.mem_map_of_mem _ ((fibrePreserving_eq_centralizer hfib).ge hf)⟩,
      (hΦ ⟨f, hf⟩ _).trans (congrArg QuotientGroup.mk (huniq h ⟨f, hf⟩ hfq).symm)⟩
  have hιc : ι ∈ Subgroup.centralizer ({ι} : Set (homeoGroup o (∅ : Set S))) :=
    Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hkerΦ : Φ.ker.map (symmetricMod o ∅ q).subtype =
      Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S)) := by
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨f, hcf, hf⟩ := hΦc c
      rw [Subgroup.coe_subtype, hcf]
      exact mk_mem_zpowers_of_descend (by omega) hq₀ hι hne he heP (hD f) (hf.symm.trans hc)
    · rw [Subgroup.zpowers_le]
      refine ⟨⟨_, Subgroup.mem_map_of_mem _ ((fibrePreserving_eq_centralizer hfib).ge hιc)⟩, (hΦ ⟨ι, hιc⟩ _).trans ?_, rfl⟩
      have h : D ⟨ι, hιc⟩ = 1 := (huniq 1 ⟨ι, hιc⟩ fun x => (hfib _ _).2 (Or.inr rfl)).symm
      show (QuotientGroup.mk (D ⟨ι, hιc⟩) : HomeoMod _ _) = 1
      rw [h, QuotientGroup.mk_one]
  have hord : orderOf (QuotientGroup.mk ι : HomeoMod o (∅ : Set S)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime (by rw [pow_two, ← QuotientGroup.mk_mul, hι2, QuotientGroup.mk_one])
      fun h => ?_
    have h1 : IsotopicThrough (homeoGroup o (∅ : Set S)) (ι : S ≃ₜ S) 1 :=
      (QuotientGroup.eq_one_iff _).1 h
    exact not_isotopicThrough_deck (J := 𝓡 2) hn hodd hq₀ o hι hne (h1.mono_group le_top)
  have hsub : (Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S))).subgroupOf
      (symmetricMod o ∅ q) = Φ.ker := by
    rw [← hkerΦ]
    exact Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _
  have hnorm : ((Subgroup.zpowers (QuotientGroup.mk ι : HomeoMod o (∅ : Set S))).subgroupOf
      (symmetricMod o ∅ q)).Normal := hsub ▸ MonoidHom.normal_ker Φ
  refine ⟨?_, Φ, fun f hf hc => ?_, hsurj, hkerΦ, hord, hnorm, ⟨?_⟩⟩
  · rw [← ncard_image_of_injective _ e.injective, heP, ncard_branchSet]
  · exact ⟨D ⟨f, Subgroup.mem_centralizer_singleton_iff.2 hc⟩, hD _, hΦ ⟨f, _⟩ hf⟩
  · exact (QuotientGroup.quotientMulEquivOfEq hsub).trans
      (QuotientGroup.quotientKerEquivOfSurjective Φ hsurj)

end Surface.BirmanHilden
