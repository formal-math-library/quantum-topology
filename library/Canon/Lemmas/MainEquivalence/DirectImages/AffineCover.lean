import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints

/-!
# Affine opens through two points

Any two points of a projective spectrum lie in a common affine open. This property passes to finite
products over an affine base, so the lattice ambients of the affine Grassmannian have it: each of
their points lies in all members of a finite affine cover.

## Main results

* `AlgebraicGeometry.Proj.exists_isAffineOpen_pair`
* `AlgebraicGeometry.isAffineOpen_of_mem_iff_pi`: products of affine opens.
* `LanglandsStatement.MatrixRealisation.exists_affineOpens_latticeAmbient`: the covers.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

/-- Any two points of a projective spectrum lie in a common affine open. -/
theorem Proj.exists_isAffineOpen_pair {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (x y : Proj 𝒜) :
    ∃ U : (Proj 𝒜).Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U := by
  have key (x : Proj 𝒜) : ∃ m > 0, ∃ f ∈ 𝒜 m, x ∈ Proj.basicOpen 𝒜 f := by
    have hx := (HomogeneousIdeal.irrelevant_le 𝒜).not.1 x.not_irrelevant_le
    push Not at hx
    obtain ⟨m, hm, h⟩ := hx
    obtain ⟨f, hf, hfx⟩ := Set.not_subset.1 h
    exact ⟨m, hm, f, hf, hfx⟩
  obtain ⟨m, hm, f, hf, hfx⟩ := key x
  obtain ⟨n, hn, g, hg, hgy⟩ := key y
  have hf' : f ^ n ∈ 𝒜 (n * m) := by simpa using SetLike.pow_mem_graded n hf
  have hg' : g ^ m ∈ 𝒜 (n * m) := by simpa [mul_comm] using SetLike.pow_mem_graded m hg
  rw [← Proj.basicOpen_pow 𝒜 f n hn] at hfx
  rw [← Proj.basicOpen_pow 𝒜 g m hm] at hgy
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  by_cases hfy : y ∈ Proj.basicOpen 𝒜 (f ^ n)
  · exact ⟨_, Proj.isAffineOpen_basicOpen 𝒜 _ hf' hnm, hfx, hfy⟩
  by_cases hgx : x ∈ Proj.basicOpen 𝒜 (g ^ m)
  · exact ⟨_, Proj.isAffineOpen_basicOpen 𝒜 _ hg' hnm, hgx, hgy⟩
  exact ⟨_, Proj.isAffineOpen_basicOpen 𝒜 _ (add_mem hf' hg') hnm,
    fun h ↦ hfx ((x.asHomogeneousIdeal.toIdeal.add_mem_iff_left (not_not.1 hgx)).1 h),
    fun h ↦ hgy ((y.asHomogeneousIdeal.toIdeal.add_mem_iff_right (not_not.1 hfy)).1 h)⟩

/-- The part of a finite product over an affine base that lies over affine opens of the factors is
affine. -/
theorem isAffineOpen_of_mem_iff_pi {S : Scheme.{u}} [IsAffine S] {J : Type*} {Y : J → Over S}
    [HasProduct Y] {U : ∀ j, (Y j).left.Opens} (hU : ∀ j, IsAffineOpen (U j))
    {W : (∏ᶜ Y).left.Opens} (hW : ∀ x, x ∈ W ↔ ∀ j, (Pi.π Y j).left x ∈ U j) :
    IsAffineOpen W := by
  have hr (j : J) : Set.range (W.ι ≫ (Pi.π Y j).left) ⊆ Set.range (U j).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    exact (hW _).1 x.2 j
  let l (j : J) := IsOpenImmersion.lift (U j).ι (W.ι ≫ (Pi.π Y j).left) (hr j)
  have hl (j : J) : l j ≫ (U j).ι = W.ι ≫ (Pi.π Y j).left := IsOpenImmersion.lift_fac _ _ _
  let D := WidePullbackShape.wideCospan S (fun j ↦ (U j).toScheme) fun j ↦ (U j).ι ≫ (Y j).hom
  let c : Cone D := WidePullbackShape.mkCone (W.ι ≫ (∏ᶜ Y).hom) l fun j ↦ by
    show l j ≫ (U j).ι ≫ (Y j).hom = _
    rw [← Category.assoc, hl, Category.assoc, Over.w]
    rfl
  have : ∀ i, IsAffine (D.obj i) := by
    rintro (_ | j)
    · exact ‹IsAffine S›
    · exact hU j
  let p (s : Cone D) (j : J) : s.pt ⟶ (U j).toScheme := s.π.app (some j)
  have hp (s : Cone D) (j : J) : (p s j ≫ (U j).ι) ≫ (Y j).hom = s.π.app none :=
    (Category.assoc _ _ _).trans (s.w (WidePullbackShape.Hom.term j))
  let P (s : Cone D) : Over S := Over.mk (s.π.app none)
  let q (s : Cone D) : P s ⟶ ∏ᶜ Y := Pi.lift fun j ↦ Over.homMk (p s j ≫ (U j).ι) (hp s j)
  have hqπ (s : Cone D) (j : J) : (q s).left ≫ (Pi.π Y j).left = p s j ≫ (U j).ι :=
    over_pi_lift_left _ j
  have hq (s : Cone D) : Set.range (q s).left ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine (hW _).2 fun j ↦ ?_
    rw [← Scheme.Hom.comp_apply, hqπ, Scheme.Hom.comp_apply]
    exact (p s j x).2
  let r (s : Cone D) : (P s).left ⟶ W.toScheme := IsOpenImmersion.lift W.ι (q s).left (hq s)
  have hr' (s : Cone D) : r s ≫ W.ι = (q s).left := IsOpenImmersion.lift_fac _ _ _
  refine Scheme.isAffine_of_isLimit c ⟨r, ?_, fun s m hm ↦ ?_⟩
  · rintro s (_ | j)
    · show r s ≫ W.ι ≫ (∏ᶜ Y).hom = s.π.app none
      rw [← Category.assoc, hr']
      exact Over.w (q s)
    · show r s ≫ l j = p s j
      rw [← cancel_mono (U j).ι, Category.assoc, hl, ← Category.assoc, hr', hqπ]
  · refine (cancel_mono W.ι).1 (Eq.trans (over_pi_hom_ext ?_ fun j ↦ ?_) (hr' s).symm)
    · exact (Category.assoc _ _ _).trans ((hm none).trans (Over.w (q s)).symm)
    · refine Eq.trans ?_ ((congrArg (· ≫ (U j).ι) (hm (some j))).trans (hqπ s j).symm)
      exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (hl j).symm).trans
        (Category.assoc _ _ _).symm)

/-- If any two points of a quasi-compact scheme lie in a common affine open, then affine opens that
contain a given point cover the scheme. -/
theorem exists_affineOpens_of_pair {X : Scheme.{u}} [CompactSpace X]
    (h : ∀ x y : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U) (x : X) :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ j, IsAffineOpen (U j) ∧ x ∈ U j) ∧ ⨆ j, U j = ⊤ := by
  choose U hU hx hy using h x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (U y : Set X)) (fun y ↦ (U y).2)
    fun y _ ↦ Set.mem_iUnion.2 ⟨y, hy y⟩
  refine ⟨t.card, fun j ↦ U (t.equivFin.symm j), fun j ↦ ⟨hU _, hx _⟩, top_unique fun y _ ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact Opens.mem_iSup.2 ⟨t.equivFin ⟨z, hz⟩, by simpa using hyz⟩

end AlgebraicGeometry

namespace LanglandsStatement

open AlgebraicGeometry

/-- Any two points of the union of the Grassmannians lie in a common affine open. -/
theorem exists_isAffineOpen_pair_latticeFactor (K : Type u) [CommRing K] (ι : Type u) [Fintype ι]
    (x y : (latticeFactor K ι).left) :
    ∃ U : (latticeFactor K ι).left.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U := by
  obtain ⟨d, z, rfl⟩ := exists_latticeFactorι K ι x
  obtain ⟨e, w, rfl⟩ := exists_latticeFactorι K ι y
  by_cases h : d = e
  · subst h
    obtain ⟨U, hU, hz, hw⟩ := Proj.exists_isAffineOpen_pair _ z w
    exact ⟨latticeFactorι K ι d ''ᵁ U, hU.image_of_isOpenImmersion _, ⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
  · obtain ⟨U, hU, hz, -⟩ := Proj.exists_isAffineOpen_pair _ z z
    obtain ⟨V, hV, hw, -⟩ := Proj.exists_isAffineOpen_pair _ w w
    refine ⟨latticeFactorι K ι d ''ᵁ U ⊔ latticeFactorι K ι e ''ᵁ V,
      (hU.image_of_isOpenImmersion _).sup_of_disjoint (hV.image_of_isOpenImmersion _) ?_,
      .inl ⟨z, hz, rfl⟩, .inr ⟨w, hw, rfl⟩⟩
    rw [← Opens.coe_disjoint, Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact h (latticeFactorι_eq K ι hb).symm

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- Any two points of the lattice ambient lie in a common affine open. -/
theorem exists_isAffineOpen_pair (K : Type u) [CommRing K] (x y : (ρ.latticeAmbient N K).left) :
    ∃ U : (ρ.latticeAmbient N K).left.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U := by
  choose U hU hx hy using fun j ↦ exists_isAffineOpen_pair_latticeFactor K (ρ.Slots j N)
    (ρ.ambientFactor N K j x) (ρ.ambientFactor N K j y)
  exact ⟨⟨⋂ j, ρ.ambientFactor N K j ⁻¹' U j, isOpen_iInter_of_finite fun j ↦
    (U j).2.preimage (ρ.ambientFactor N K j).continuous⟩,
      isAffineOpen_of_mem_iff_pi hU fun _ ↦ Set.mem_iInter, Set.mem_iInter.2 hx,
      Set.mem_iInter.2 hy⟩

/-- **Affine covers around a point**: a point of the lattice ambient over a field lies in all
members of a finite affine cover. -/
theorem exists_affineOpens_latticeAmbient {K : Type u} [Field K]
    (s : Spec (CommRingCat.of K) ⟶ (ρ.latticeAmbient N k).left) :
    ∃ (n : ℕ) (U : Fin n → (ρ.latticeAmbient N k).left.Opens),
      (∀ j, IsAffineOpen (U j) ∧ Set.range s ⊆ U j) ∧ ⨆ j, U j = ⊤ := by
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  obtain ⟨n, U, hU, h⟩ := exists_affineOpens_of_pair (ρ.exists_isAffineOpen_pair N k)
    (s (IsLocalRing.closedPoint K))
  refine ⟨n, U, fun j ↦ ⟨(hU j).1, ?_⟩, h⟩
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim (α := PrimeSpectrum K) x (IsLocalRing.closedPoint K)]
  exact (hU j).2

end MatrixRealisation

end LanglandsStatement
