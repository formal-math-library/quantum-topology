/-
Kuperberg's theorem on the B2 spider from the classification of the non-elliptic webs.
-/
import Canon.Lemmas.Skein.Spider.B2.Leading
import Canon.Lemmas.Skein.Spider.B2.Spanning
import Canon.Lemmas.WebCategory.FullFaithful
import Canon.Lemmas.WebCategory.InvariantPaths
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Bases by non-elliptic B2 webs

When the non-elliptic webs with the ends `x` go injectively to the weight paths of `x` to zero,
the numbers of non-elliptic webs and of paths, the rank of their state sums and the dimensions of
the web space and of the invariants of `V(x)` agree.  So these webs form bases, and by bending
strands the interpretation of the spider is full and faithful.

* `Skein.B2.pathsTo`: the paths of a word to zero.
* `Skein.B2.pathData`: weights and ranks of the labels.
* `Skein.B2.finrank_invariants_le`: invariants are at most as many as paths.
* `Skein.B2.basis_of_code`: the bases.
* `Skein.B2.spiderFunctor_equivalence_of_code`: the theorem from the classification.
-/

open CategoryTheory MonoidalCategory PresentedBicategory QuantumGroup

namespace Skein.B2

open PlanarWebSignature

/-- Fitting is decidable. -/
instance decidableFits : ∀ (π : List Label) (w t : ℤ × ℤ), Decidable (Fits w π t)
  | [], w, t => inferInstanceAs (Decidable (w = t))
  | e :: π, w, t =>
    have := decidableFits π (w + wt e) t
    inferInstanceAs (Decidable (0 ≤ w + wt e ∧ (e = 6 → 0 < w.1) ∧ Fits (w + wt e) π t))

/-- The weight paths of a word to zero. -/
def pathsTo (x : List Strand) : Finset (List Label) :=
  (stateList x).toFinset.filter fun π => Fits 0 π 0 ∧ strands π = x

/-- Membership in the paths of a word. -/
theorem mem_pathsTo {x : List Strand} {π : List Label} :
    π ∈ pathsTo x ↔ Fits 0 π 0 ∧ strands π = x := by
  simp only [pathsTo, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  exact fun h => mem_stateList (forall₂_allowed_iff.2 h.2)

/-- The lowering operators raise the index of a label. -/
theorem lt_of_mem_lower : ∀ i m, ∀ p ∈ lower i m, m < p.2 := by decide

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The weights and ranks of the labels; the zero weight of the five-dimensional module is moved
by the lowering operator of the short node. -/
def pathData : (strandModelRealization q (model q) rfl).PathData where
  wt _ l := labelWeight l
  rank _ l := l.val
  Flat c l i := c = Strand.double ∧ l = 6 ∧ i = 0
  coord_K c i x l := by
    refine (DFunLike.congr_fun (strandCoord_rho q (.torus i) c x) l).trans ?_
    have hd : ∀ a, ((q ^ CartanDatum.typeB2.d i) ^ labelWeight a i : Kˣ) =
        q ^ torusExponent i a := fun a => by
      rw [torusExponent, zpow_mul, ← zpow_natCast q]
      fin_cases i <;> rfl
    rw [hd]
    change labelOpOf q (.torus i) (strandCoord q c x) l = _ * strandCoord q c x l
    induction strandCoord q c x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
    | single a r =>
      rcases eq_or_ne l a with rfl | h
      · simp [labelOpOf, mul_comm]
      · simp [labelOpOf, Finsupp.single_eq_of_ne h]
  coord_F c i x l' hx := by
    refine (DFunLike.congr_fun (strandCoord_rho q (.lowering i) c x) l').trans ?_
    rw [labelOpOf, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finsupp.smul_apply]
    refine mul_eq_zero_of_right _ ?_
    have hle : ¬ m < l' := fun h => Finsupp.mem_support_iff.1 hm (hx m h)
    have hl := lt_of_mem_lower i m
    change ((lower i m).map fun p => Finsupp.single p.2 (Mono.eval q p.1)).sum l' = 0
    generalize lower i m = ps at hl
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := hl p List.mem_cons_self
      rw [List.map_cons, List.sum_cons, Finsupp.add_apply,
        ih fun r hr => hl r (List.mem_cons_of_mem _ hr), add_zero,
        Finsupp.single_eq_of_ne fun e => hle (by rw [e]; exact hp)]
  flat_wt := by
    rintro c l i ⟨-, rfl, rfl⟩
    rfl
  flat_move := by
    rintro c l i ⟨-, rfl, rfl⟩
    refine ⟨7, qInt q 2, qInt_two_ne_zero q, fun x _ => ?_⟩
    refine (DFunLike.congr_fun (strandCoord_rho q (.lowering 0) c x) 7).trans ?_
    change labelOpOf q (.lowering 0) (strandCoord q c x) 7 = _ * strandCoord q c x 6
    induction strandCoord q c x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
    | single a r =>
      rw [labelOpOf, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
      fin_cases a <;> simp [lower, Mono.eval_mk, mul_comm]

/-- The weight of a state in the sense of paths is its total weight. -/
theorem total_eq {x : List Strand} {s : List Label} (hl : x.length = s.length) :
    (pathData q).total x s 0 = (wsum s).1 ∧ (pathData q).total x s 1 = (wsum s).2 := by
  induction x generalizing s with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hl.symm
    simp [StrandRealization.PathData.total, wsum]
  | cons c x ih =>
    obtain _ | ⟨l, s⟩ := s
    · simp at hl
    · obtain ⟨h0, h1⟩ := ih (Nat.succ.inj hl)
      simp [StrandRealization.PathData.total, pathData, wsum, wt] at h0 h1 ⊢
      exact ⟨h0, h1⟩

/-- A path of weight zero on the states of a word fits. -/
theorem fits_of_isPath {x y : List Strand} {s t : List Label} (hl : x.length = s.length)
    (ht : strands t = y) (h : (pathData q).IsPath (x ++ y) (s ++ t))
    (h0 : ∀ i, (pathData q).total (x ++ y) (s ++ t) i = 0) : Fits (wsum s) t 0 := by
  induction y generalizing x s t with
  | nil =>
    obtain rfl : t = [] := List.map_eq_nil_iff.1 ht
    have h₀ := h0 0
    have h₁ := h0 1
    simp only [List.append_nil] at h₀ h₁
    rw [(total_eq q hl).1] at h₀
    rw [(total_eq q hl).2] at h₁
    exact Prod.ext h₀ h₁
  | cons c y ih =>
    obtain _ | ⟨l, t⟩ := t
    · simp at ht
    obtain ⟨hc, ht⟩ := List.cons.inj ht
    have e : (x ++ [c]).length = (s ++ [l]).length := by simp [hl]
    have hw : wsum s + wt l = wsum (s ++ [l]) := by simp [wsum]
    refine ⟨?_, ?_, ?_⟩
    · rw [hw]
      have g₀ := StrandRealization.PathData.IsPath.total_prefix_nonneg e (P := pathData q)
        (y := y) (t := t) (by simpa using h) 0 (by simpa using h0 0)
      have g₁ := StrandRealization.PathData.IsPath.total_prefix_nonneg e (P := pathData q)
        (y := y) (t := t) (by simpa using h) 1 (by simpa using h0 1)
      rw [(total_eq q e).1] at g₀
      rw [(total_eq q e).2] at g₁
      exact ⟨g₀, g₁⟩
    · rintro rfl
      have g := StrandRealization.PathData.IsPath.total_prefix_pos (P := pathData q) hl h 0
        ⟨hc.symm, rfl, rfl⟩ (h0 0)
      rwa [(total_eq q hl).1] at g
    · rw [hw]
      exact ih e ht (by simpa using h) fun i => by simpa using h0 i

/-- The interpretation is additive. -/
instance : (interpretationFunctor q).Additive :=
  StrandRealization.functor_additive ..

/-- An invariant read in coordinates, linearly. -/
def invariantCoord (x : List Strand) :
    (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
      tensorWord (strandRep q) x) →ₗ[K] (List Label →₀ K) where
  toFun φ := (strandModelRealization q (model q) rfl).wordCoord x (φ.1 (1 : K))
  map_add' _ _ := map_add ((strandModelRealization q (model q) rfl).wordCoord x) _ _
  map_smul' r _ := map_smul ((strandModelRealization q (model q) rfl).wordCoord x) r _

/-- The invariants of a word are at most as many as its paths. -/
theorem finrank_invariants_le (x : List Strand) :
    Module.finrank K (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
      tensorWord (strandRep q) x) ≤ (pathsTo x).card := by
  let e := LinearMap.pi fun π : pathsTo x => Finsupp.lapply π.1 ∘ₗ invariantCoord q x
  have he : Function.Injective e := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun φ hφ => ?_)
    refine (pathData q).eq_zero_of_paths hq.out φ fun s hp h0 => ?_
    by_cases hs : List.Forall₂ Allowed x s
    · have hx := forall₂_allowed_iff.1 hs
      refine congrFun hφ ⟨s, mem_pathsTo.2 ⟨?_, hx⟩⟩
      exact fits_of_isPath q (x := []) (s := []) rfl hx hp h0
    · exact (Finsupp.mem_supported' K _).1
        ((strandModelRealization q (model q) rfl).wordCoord_mem x _) s hs
  refine (LinearMap.finrank_le_finrank_of_injective he).trans ?_
  simp

/-- The state sums of the combinations of webs from the empty word, as values on morphisms. -/
def webCoord (x : List Strand) : ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) →ₗ[K] (List Label →₀ K) :=
  invariantCoord q x ∘ₗ (interpretationFunctor q).mapLinearMap K

/-- The values on morphisms are the state sums of webs. -/
theorem range_webCoord (x : List Strand) : LinearMap.range (webCoord q x) = reach q x := by
  have e : ∀ (m : signature.Diagram K) (hm : m ∈ webSpan K (S := signature) [] x),
      webCoord q x (PlanarWebCategory.homMk (s := (⟨[]⟩ : Spider q)) (t := ⟨x⟩) m hm) =
        stateOp (model q).loc m (Finsupp.single [] 1) :=
    fun m hm => wordCoord_map q (X := ⟨[]⟩) (Y := ⟨x⟩) hm (1 : K)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact (e m hm).symm ▸ mem_reach q hm
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, e m hm⟩

variable {q}

/-- The hypothesis of the classification: an injection of the non-elliptic webs with the ends `x`
into the paths of `x` to zero. -/
abbrev HasCode (x : List Strand) : Prop :=
  ∃ code : {c : extendedSignature.WebClass [] x // IsNonElliptic c} → List Label,
    Function.Injective code ∧ ∀ c, Fits 0 (code c) 0 ∧ strands (code c) = x

/-- The basis webs form a basis, there are as many as paths, and the interpretation is
bijective on them. -/
theorem basis_of_code {x : List Strand} (h : HasCode x) :
    LinearIndependent K (basisWeb q (s := x)) ∧
      Module.finrank K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) = (pathsTo x).card ∧
      Function.Bijective ((interpretationFunctor q).map : ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) → _) := by
  obtain ⟨code, hinj, hcode⟩ := h
  let g : {c : extendedSignature.WebClass [] x // IsNonElliptic c} → pathsTo x :=
    fun c => ⟨code c, mem_pathsTo.2 (hcode c)⟩
  have hg : Function.Injective g := fun a b e => hinj (congrArg Subtype.val e)
  have := Finite.of_injective g hg
  have := Fintype.ofFinite {c : extendedSignature.WebClass [] x // IsNonElliptic c}
  have hspan := span_basisWeb_eq_top q x
  have hfin : Module.Finite K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) :=
    ⟨hspan ▸ Submodule.fg_span (Set.finite_range _)⟩
  have h1 : Fintype.card {c : extendedSignature.WebClass [] x // IsNonElliptic c} ≤
      (pathsTo x).card := by simpa using Fintype.card_le_of_injective g hg
  have h2 : (pathsTo x).card ≤ Module.finrank K (LinearMap.range (webCoord q x)) := by
    rw [range_webCoord]
    exact card_le_finrank_reach q _ fun π hπ => mem_pathsTo.1 hπ
  have h3 : Module.finrank K (LinearMap.range (webCoord q x)) ≤
      Module.finrank K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) := LinearMap.finrank_range_le _
  have h4 : Module.finrank K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) ≤
      Fintype.card {c : extendedSignature.WebClass [] x // IsNonElliptic c} := by
    rw [← finrank_top K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩), ← hspan]
    exact finrank_range_le_card _
  have hker : LinearMap.ker (webCoord q x) = ⊥ := by
    have := LinearMap.finrank_range_add_finrank_ker (webCoord q x)
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hmap : Function.Injective ((interpretationFunctor q).mapLinearMap K :
      ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) →ₗ[K] _) :=
    Function.Injective.of_comp (f := invariantCoord q x) (LinearMap.ker_eq_bot.1 hker)
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by
    change _ = Module.finrank K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩); omega), by omega, hmap, ?_⟩
  have h5 := finrank_invariants_le q x
  have h6 := LinearMap.finrank_le_finrank_of_injective hmap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm h6 (h5.trans (by omega)))).1 hmap

/-- Composition with isomorphisms on both sides, as a linear map. -/
def invariantEquiv (x : List Strand) :
    (((interpretation q).functor.obj ⟨[]⟩) ⟶ (interpretation q).functor.obj ⟨x⟩) ≃ₗ[K]
      (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
        tensorWord (strandRep q) x) :=
  Linear.homCongr K (Functor.Monoidal.εIso (interpretation q).functor).symm
    (PlanarWebCategory.wordIso (interpretation q).functor (interpretation q).strandIso x)

/-- With the classification in all words, the interpretation is full and faithful. -/
theorem full_and_faithful_of_code (h : ∀ x, HasCode x) :
    (interpretationFunctor q).Full ∧ (interpretationFunctor q).Faithful :=
  PlanarWebCategory.full_and_faithful_of_bijective_map _ fun t => (basis_of_code (h t)).2.2

/-- The intertwiners `V₁ ⊗ V₁ ⟶ V₂` form a line. -/
theorem finrank_vertex_of_code (h : ∀ x, HasCode x) :
    Module.finrank K (B2Fundamental.V₁ q ⊗ B2Fundamental.V₁ q ⟶ B2Fundamental.V₂ q) = 1 := by
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_of_code (q := q) h
  let S : Strand → Spider q := fun c => PlanarWebCategory.ofColour (relations q) c
  let := PlanarWebCategory.strandPairing (relations q) Strand.single
  let e₀ : ((S .single ⊗ S .single : Spider q) ⟶ S .double) ≃ₗ[K]
      (S .single ⟶ S .single ⊗ S .double) :=
    { tensorLeftHomEquiv (S .single) (S .single) (S .single) (S .double) with
      map_add' := fun f g => by simp [tensorLeftHomEquiv, Preadditive.comp_add]
      map_smul' := fun r f => by simp [tensorLeftHomEquiv] }
  let e₁ : (S .single ⟶ S .single ⊗ S .double) ≃ₗ[K]
      ((S .single ⊗ 𝟙_ (Spider q)) ⟶ S .single ⊗ S .double) :=
    Linear.homCongr K (ρ_ (S .single)).symm (Iso.refl _)
  let e₂ : ((S .single ⊗ 𝟙_ (Spider q)) ⟶ S .single ⊗ S .double) ≃ₗ[K]
      (𝟙_ (Spider q) ⟶ S .single ⊗ (S .single ⊗ S .double)) :=
    { tensorLeftHomEquiv (𝟙_ (Spider q)) (S .single) (S .single) (S .single ⊗ S .double) with
      map_add' := fun f g => by simp [tensorLeftHomEquiv, Preadditive.comp_add]
      map_smul' := fun r f => by simp [tensorLeftHomEquiv] }
  let e₃ : ((S .single ⊗ S .single : Spider q) ⟶ S .double) ≃ₗ[K]
      ((interpretation q).functor.obj (S .single ⊗ S .single) ⟶
        (interpretation q).functor.obj (S .double)) :=
    LinearEquiv.ofBijective ((interpretationFunctor q).mapLinearMap K)
      ⟨hfaith.map_injective, hfull.map_surjective⟩
  let e₄ := Linear.homCongr K
    ((Functor.Monoidal.μIso (interpretation q).functor (S .single) (S .single)).symm ≪≫
      ((interpretation q).strandIso .single ⊗ᵢ (interpretation q).strandIso .single))
    ((interpretation q).strandIso .double)
  have e := ((e₀.trans e₁).trans e₂).symm.trans (e₃.trans e₄)
  refine e.finrank_eq.symm.trans ?_
  refine ((basis_of_code (q := q) (h [.single, .single, .double])).2.1).trans ?_
  decide +kernel

/-- Kuperberg's theorem on the B2 spider, given that the non-elliptic webs inject into the weight
paths. -/
theorem spiderFunctor_equivalence_of_code (h : ∀ x, HasCode x) :
    Module.finrank K (B2Fundamental.V₁ q ⊗ B2Fundamental.V₁ q ⟶ B2Fundamental.V₂ q) = 1 ∧
      ∃ Φ : SpiderFunctor q,
        (Φ.functor.Full ∧ Φ.functor.Faithful ∧ Φ.functor.essImage = isTensorWord (strandRep q)) ∧
        ∀ s : List Strand,
          (LinearIndependent K (basisWeb q (s := s)) ∧
            Submodule.span K (Set.range (basisWeb q (s := s))) = ⊤) ∧
          (LinearIndependent K (fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
              Φ.invariant c.1) ∧
            Submodule.span K
                (Set.range fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
                  Φ.invariant c.1) = ⊤) ∧
          Module.finrank K ((⟨[]⟩ : Spider q) ⟶ ⟨s⟩) =
            Module.finrank K
              (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
                tensorWord (strandRep q) s) := by
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_of_code (q := q) h
  refine ⟨finrank_vertex_of_code h, interpretation q,
    ⟨hfull, hfaith, PlanarWebCategory.essImage_eq_isTensorWord _ (interpretation q).strandIso⟩,
    fun s => ?_⟩
  obtain ⟨hli, -, hbij⟩ := basis_of_code (q := q) (h s)
  let e : ((⟨[]⟩ : Spider q) ⟶ ⟨s⟩) ≃ₗ[K]
      (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
        tensorWord (strandRep q) s) :=
    (LinearEquiv.ofBijective ((interpretationFunctor q).mapLinearMap K) hbij).trans
      (invariantEquiv s)
  have he : (fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
      (interpretation q).invariant c.1) = e ∘ basisWeb q := rfl
  refine ⟨⟨hli, span_basisWeb_eq_top q s⟩, ⟨?_, ?_⟩, e.finrank_eq⟩
  · rw [he]
    exact hli.map' e.toLinearMap e.ker
  · rw [he, Set.range_comp]
    change Submodule.span K (e.toLinearMap '' _) = ⊤
    rw [Submodule.span_image, span_basisWeb_eq_top q s, Submodule.map_top, LinearEquiv.range]

end

end Skein.B2
