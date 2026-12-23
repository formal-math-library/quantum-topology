import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothLocality
import Canon.Lemmas.MainEquivalence.SingularSupport.EigenvalueLocus

/-!
# Eigenvalues of graded endomorphisms on the singularities

A class `c` of degree `d` of endomorphisms of a coherent semifree module acts on all graded
endomorphisms by composition, linearly over the ring of functions on the singularities. The points
of the singularities at which a scalar is an eigenvalue form a closed subset of the singular
support, compatible with smooth maps of algebras. If `d` and the scalar are not zero it does not
meet the zero section, and if `c` is not nilpotent it is not empty for some nonzero scalar, the
ground field being algebraically closed.

## Main definitions and results

* `DerivedGeometry.DG.TotalHom.composeBefore`: composition before a class of any degree.
* `DerivedGeometry.DG.eigenvalueLocus`: the points at which a scalar is an eigenvalue.
* `DerivedGeometry.DG.isClosed_eigenvalueLocus`,
  `DerivedGeometry.DG.eigenvalueLocus_subset_mapSupport`.
* `DerivedGeometry.DG.disjoint_eigenvalueLocus_zeroSectionLocus`.
* `DerivedGeometry.DG.exists_nonempty_eigenvalueLocus`.
* `DerivedGeometry.DG.isPullbackLocus_eigenvalueLocus`: smooth maps.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  {F G H : SemifreeModule R.obj}

/-- Composition before a class of any degree, as a map of the total modules over the singularity
ring. -/
noncomputable def TotalHom.composeBefore {d : ℤ} (f : homHomology F.toDGModule G.toDGModule d) :
    TotalHom G H →ₗ[SingularityRing R] TotalHom F H where
  toFun := (exists_precompose f).choose
  map_add' := map_add _
  map_smul' := (exists_precompose f).choose_spec.2

/-- The values of composition before a class on homogeneous elements. -/
theorem TotalHom.composeBefore_of {d : ℤ} (f : homHomology F.toDGModule G.toDGModule d) {m l : ℤ}
    (h : d + m = l) (z : homHomology G.toDGModule H.toDGModule m) :
    TotalHom.composeBefore f (DirectSum.of _ m z) = DirectSum.of _ l (homComp h z f) :=
  (exists_precompose f).choose_spec.1 m l h z

/-- A power of composition with a class of degree different from zero has its values in the
multiples of the classes of degree two, if the total module is finite. -/
theorem exists_range_composeBefore_pow_le [Module.Finite (SingularityRing R) (TotalHom F F)] {d : ℤ}
    (hd : d ≠ 0) (c : homHomology F.toDGModule F.toDGModule d) :
    ∃ n : ℕ, LinearMap.range ((TotalHom.composeBefore c : Module.End (SingularityRing R)
        (TotalHom F F)) ^ n) ≤
      Ideal.span (Set.range (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R)
        (DegreeTwoClass R))) • ⊤ := by
  classical
  let I : Ideal (SingularityRing R) := Ideal.span (Set.range (SymmetricAlgebra.ι
    (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R)))
  let J : Submodule (SingularityRing R) (TotalHom F F) := I • ⊤
  let T : Module.End (SingularityRing R) (TotalHom F F) := TotalHom.composeBefore c
  have hι : ∀ (ξ : DegreeTwoClass R) (x : TotalHom F F), SymmetricAlgebra.ι _ _ ξ • x ∈ J :=
    fun ξ x => Submodule.smul_mem_smul (Ideal.subset_span ⟨ξ, rfl⟩) Submodule.mem_top
  let proj (m : ℤ) : TotalHom F F →+ TotalHom F F :=
    (DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) m).comp
      (DFinsupp.evalAddMonoidHom m)
  have hproj_of : ∀ (m n : ℤ) (y : homHomology F.toDGModule F.toDGModule n),
      proj m (DirectSum.of _ n y) = if m = n then DirectSum.of _ n y else 0 := by
    intro m n y
    change DirectSum.of _ m
      (DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) n y m) = _
    split_ifs with h
    · obtain rfl := h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  have hhom : ∀ y ∈ J, ∀ m, proj m y ∈ J := by
    have hr : ∀ r ∈ I, ∀ (x : TotalHom F F) m, proj m (r • x) ∈ J := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨ξ, rfl⟩ := hr
        intro x m
        induction x using DirectSum.induction_on with
        | zero => rw [smul_zero, map_zero]; exact zero_mem J
        | add x y hx hy => rw [smul_add, map_add]; exact add_mem hx hy
        | of n y =>
          have h := hι ξ (DirectSum.of _ n y)
          rw [ι_smul_of] at h ⊢
          rw [hproj_of]
          split_ifs
          exacts [h, zero_mem J]
      | zero => intro x m; rw [zero_smul, map_zero]; exact zero_mem J
      | add r s _ _ hr hs => intro x m; rw [add_smul, map_add]; exact add_mem (hr x m) (hs x m)
      | smul a r _ hr => intro x m; rw [smul_eq_mul, mul_comm, mul_smul]; exact hr _ m
    intro y hy m
    induction hy using Submodule.smul_induction_on' with
    | smul r hr' x _ => exact hr r hr' x m
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := SingularityRing R) (M := TotalHom F F)
  let D : Finset ℤ := t.biUnion fun x => DFinsupp.support x
  have hD : ∀ m ∉ D, ∀ x, proj m x ∈ J := by
    intro m hm x
    have hs : ∀ (s : SingularityRing R) (x : TotalHom F F), proj m x ∈ J → proj m (s • x) ∈ J := by
      intro s
      induction s using SymmetricAlgebra.induction with
      | algebraMap r =>
        intro x hx
        have h : proj m (algebraMap _ (SingularityRing R) r • x) =
            algebraMap _ (SingularityRing R) r • proj m x := by
          clear hx
          induction x using DirectSum.induction_on with
          | zero => rw [smul_zero, map_zero, smul_zero]
          | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
          | of n y =>
            rw [algebraMap_smul_of, hproj_of, hproj_of]
            split_ifs
            exacts [(algebraMap_smul_of r n y).symm, (smul_zero _).symm]
        rw [h]
        exact J.smul_mem _ hx
      | ι ξ => exact fun x _ => hhom _ (hι ξ x) m
      | mul a b ha hb => intro x hx; rw [mul_smul]; exact ha _ (hb _ hx)
      | add a b ha hb => intro x hx; rw [add_smul, map_add]; exact add_mem (ha _ hx) (hb _ hx)
    refine Submodule.span_induction (p := fun x _ => proj m x ∈ J) (fun x hx => ?_)
      (by rw [map_zero]; exact zero_mem J)
      (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun s x _ hx => hs s x hx) (ht ▸ Submodule.mem_top : x ∈ _)
    have h : x m = 0 := by
      by_contra h
      exact hm (Finset.mem_biUnion.2 ⟨x, hx, DFinsupp.mem_support_iff.2 h⟩)
    change DirectSum.of _ m (x m) ∈ J
    rw [h, map_zero]
    exact zero_mem J
  have hT : ∀ (n : ℕ) (i j : ℤ) (_ : i + n * d = j) (y : homHomology F.toDGModule F.toDGModule i),
      ∃ z, (T ^ n) (DirectSum.of _ i y) = DirectSum.of _ j z := by
    intro n i
    induction n with
    | zero =>
      intro j h y
      obtain rfl : i = j := by simpa using h
      exact ⟨y, rfl⟩
    | succ n ih =>
      intro j h y
      obtain ⟨z, hz⟩ := ih _ rfl y
      have h' : d + (i + n * d) = j := by rw [← h]; push_cast; ring
      exact ⟨homComp h' z c, by
        rw [pow_succ', Module.End.mul_apply, hz]
        exact TotalHom.composeBefore_of c h' z⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ D, i + n * d ∉ D := by
    refine ⟨2 * D.sup Int.natAbs + 1, fun i hi hi' => ?_⟩
    have h₁ : i.natAbs ≤ D.sup Int.natAbs := Finset.le_sup hi
    have h₂ := Finset.le_sup (f := Int.natAbs) hi'
    have h₃ : 1 ≤ d.natAbs := Int.natAbs_pos.2 hd
    have h₄ := Nat.le_mul_of_pos_right (2 * D.sup Int.natAbs + 1) h₃
    rw [← Int.natAbs_natCast (2 * D.sup Int.natAbs + 1), ← Int.natAbs_mul] at h₄
    omega
  refine ⟨n, ?_⟩
  rintro _ ⟨x, rfl⟩
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem J
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | of i y =>
    by_cases hi : i ∈ D
    · obtain ⟨z, hz⟩ := hT n i _ rfl y
      have h := hD _ (hn i hi) (DirectSum.of _ _ z)
      rw [hproj_of, if_pos rfl, ← hz] at h
      exact h
    · have h := hD i hi (DirectSum.of _ i y)
      rw [hproj_of, if_pos rfl] at h
      exact Submodule.smul_top_le_comap_smul_top I (T ^ n) h

section Field

variable {k : Type u} [Field k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  {F F' : SemifreeModule R.obj} {d : ℤ}

/-- The points of the singularities at which `a` is an eigenvalue of composition with a class `c` on
the graded endomorphisms. -/
noncomputable def eigenvalueLocus (c : homHomology F.toDGModule F.toDGModule d) (a : k) :
    Set (PrimeSpectrum (SingularityRing R)) :=
  Module.End.eigenvalueLocus (E := TotalHom F F) (TotalHom.composeBefore c)
    (algebraMap (CommDGAlgCat.zeroHomology R) _ (algebraMap k _ a))

variable {c : homHomology F.toDGModule F.toDGModule d} {a : k}

/-- Eigenvalues on a coherent module occur on the singular support only. -/
theorem eigenvalueLocus_subset_mapSupport (hF : F.toDGModule.IsCoherent) :
    eigenvalueLocus c a ⊆ mapSupport F :=
  mapSupport_eq_support hF ▸ Module.End.eigenvalueLocus_subset_support

/-- Classes that correspond along a homotopy equivalence have the same eigenvalues. -/
theorem eigenvalueLocus_eq_of_equiv {c' : homHomology F'.toDGModule F'.toDGModule d}
    (f : homHomology F'.toDGModule F.toDGModule 0) (g : homHomology F.toDGModule F'.toDGModule 0)
    (hfg : homComp (add_zero 0) f g = homId F.toDGModule)
    (hgf : homComp (add_zero 0) g f = homId F'.toDGModule)
    (h : homComp (zero_add d) c f = homComp (add_zero d) f c') :
    eigenvalueLocus c a = eigenvalueLocus c' a := by
  refine Module.End.eigenvalueLocus_eq_of_equiv
    ((TotalHom.precompEquiv f g hfg hgf).trans (TotalHom.postcompEquiv f g hfg hgf)) fun x => ?_
  change TotalHom.postcomp g (TotalHom.precomp f (TotalHom.composeBefore c x)) =
    TotalHom.composeBefore c' (TotalHom.postcomp g (TotalHom.precomp f x))
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n y =>
    rw [TotalHom.composeBefore_of c rfl, TotalHom.precomp_of, TotalHom.precomp_of,
      TotalHom.postcomp_of, TotalHom.postcomp_of, TotalHom.composeBefore_of c' rfl,
      ← homComp_assoc (hab := zero_add d) (h := rfl), h,
      homComp_assoc (hab := add_zero d) (hbc := zero_add n) (h' := rfl),
      homComp_assoc (hbc := add_zero n) (h' := rfl)]

variable [Algebra ℚ k] (hR : IsSemifree R) [Algebra.FiniteType k R.zeroHomology]
  (hA : (differentials R).IsPerfectOfTorAmplitude 0 1) (hF : F.toDGModule.IsCoherent)

include hR hA hF

/-- The points with a given eigenvalue form a closed set. -/
theorem isClosed_eigenvalueLocus : IsClosed (eigenvalueLocus c a) :=
  have := finite_totalHom_of_isCoherent hR hA hF hF
  Module.End.isClosed_eigenvalueLocus

/-- A class of degree different from zero has no nonzero eigenvalue on the zero section. -/
theorem disjoint_eigenvalueLocus_zeroSectionLocus (hd : d ≠ 0) (ha : a ≠ 0) :
    Disjoint (eigenvalueLocus c a) (zeroSectionLocus R) := by
  have := finite_totalHom_of_isCoherent hR hA hF hF
  obtain ⟨n, hn⟩ := exists_range_composeBefore_pow_le hd c
  rw [zeroSectionLocus, ← PrimeSpectrum.zeroLocus_span]
  exact Module.End.disjoint_eigenvalueLocus_zeroLocus hn
    (((isUnit_iff_ne_zero.2 ha).map _).map _)

/-- A class that is not nilpotent has a nonzero eigenvalue at some point. -/
theorem exists_nonempty_eigenvalueLocus [IsAlgClosed k] (hc : ¬ IsNilpotent
      (TotalHom.composeBefore c : Module.End (SingularityRing R) (TotalHom F F))) :
    ∃ a : k, a ≠ 0 ∧ (eigenvalueLocus c a).Nonempty := by
  have := finite_totalHom_of_isCoherent hR hA hF hF
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have : Module.Finite R.zeroHomology (DegreeTwoClass R) := finite_degreeTwoClass G hA
  let : Algebra k (SingularityRing R) :=
    ((algebraMap (CommDGAlgCat.zeroHomology R) (SingularityRing R)).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (CommDGAlgCat.zeroHomology R) (SingularityRing R) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (CommDGAlgCat.zeroHomology R) (SingularityRing R) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R.zeroHomology) (M := DegreeTwoClass R)
    classical
    exact ⟨⟨s.image (SymmetricAlgebra.ι _ _), by
      rw [Finset.coe_image]
      exact SymmetricAlgebra.adjoin_image_eq_top hs⟩⟩
  have : Algebra.FiniteType k (SingularityRing R) := Algebra.FiniteType.trans ‹_› this
  exact Module.End.exists_nonempty_eigenvalueLocus hc

end Field

/-- Base change of graded maps respects composition with a class. -/
theorem totalHomBaseChange_composeBefore {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}
    [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    (f : A ⟶ B) {M : SemifreeModule A.obj} {d : ℤ} (c : homHomology M.toDGModule M.toDGModule d)
    (x : TotalHom M M) :
    totalHomBaseChange f M (TotalHom.composeBefore c x) =
      TotalHom.composeBefore (SemifreeModule.baseChangeHomHomology f M M d c)
        (totalHomBaseChange f M x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n y =>
    rw [TotalHom.composeBefore_of c rfl, totalHomBaseChange_of, totalHomBaseChange_of,
      SemifreeModule.baseChangeHomHomology_homComp, TotalHom.composeBefore_of _ rfl]

section Smooth

variable {k : Type u} [Field k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (hA : IsSemifree A)
  (hB : IsSemifree B) [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k B.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqB : IsQuasiSmoothAlgebra ⟨B, hB⟩)
  {f : A ⟶ B} (hflat : CommDGAlgCat.IsFlatMap f)
  (hs : (CommDGAlgCat.zeroHomologyMap f).toRingHom.Smooth)

include hA hB hqA hqB hflat hs

/-- The points with a given eigenvalue are compatible with smooth maps. -/
theorem isPullbackLocus_eigenvalueLocus [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    {M : SemifreeModule A.obj} (hM : M.toDGModule.IsCoherent)
    {d : ℤ} (c : homHomology M.toDGModule M.toDGModule d) (a : k) :
    IsPullbackLocus f (eigenvalueLocus c a)
      (eigenvalueLocus (SemifreeModule.baseChangeHomHomology f M M d c) a) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hA
  have hfin : ∀ m, (DGModule.self A.obj).HasFiniteHomology m := fun n =>
    hasFiniteHomology_self (finite_homologyModule_of_isPerfectOfTorAmplitude G hqA n)
  have h := tangentClassMap_bijective hA hB hqA hqB hflat hs
  obtain ⟨-, hspan⟩ := exists_isRelatedClass_and_span_eq_top hA hB hqA hqB hflat hs
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have := finite_totalHom_of_isCoherent hA hqA hM hM
  have hM' := SemifreeModule.isCoherent_baseChange hflat hM
  have := finite_totalHom_of_isCoherent hB hqB hM' hM'
  have hσ : ∀ r : A.zeroHomology,
      singularityMap h (algebraMap A.zeroHomology (SingularityRing A) r) =
        algebraMap B.zeroHomology (SingularityRing B) (CommDGAlgCat.zeroHomologyMap f r) :=
    fun _ => singularityMap_algebraMap ..
  have hsmul : ∀ (s : SingularityRing A) (t : TotalHom M M),
      totalHomBaseChange f M (s • t) = singularityMap h s • totalHomBaseChange f M t :=
    fun _ _ => totalHomBaseChange_smul (h := h) ..
  have ha := hσ (algebraMap k A.zeroHomology a)
  rw [AlgHom.commutes] at ha
  rw [isPullbackLocus_iff_eq_preimage h]
  refine Set.ext fun q => ?_
  have key := Module.End.mem_eigenvalueLocus_iff_of_baseChange hsmul
    (isSemilinearBaseChange_totalHom (isSemilinearBaseChange_endHomology hflat hfin hM))
    hσ (span_range_singularityMap h hspan) (totalHomBaseChange_composeBefore f c) (q := q)
    (a := algebraMap A.zeroHomology (SingularityRing A) (algebraMap k A.zeroHomology a))
  rw [ha] at key
  exact key

end Smooth

end DerivedGeometry.DG
