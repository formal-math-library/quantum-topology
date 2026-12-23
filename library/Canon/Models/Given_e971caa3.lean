import Mathlib.Topology.Spectral.Prespectral
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Mathlib.Data.SetLike.Fintype
import Canon.Lemmas.ExtendedSurface.CrossingVanishing


namespace Given_e971caa3

namespace GivenExample

end GivenExample

section
open CategoryTheory Limits AlgebraicTopology Simplicial

namespace GivenExample

noncomputable section

open Classical in
def projF (S : SSet.{0}) (R : ModuleCat.{0} ℝ) (P : ∀ n : ℕ, S _⦋n⦌ → Prop) (n : ℕ) :
    (S.chainComplex R).X n ⟶ (S.chainComplex R).X n :=
  (S.isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ (fun x => if P n x then S.ιChainComplex x else 0))

open Classical in
lemma ι_projF (S : SSet.{0}) (R : ModuleCat.{0} ℝ) (P : ∀ n : ℕ, S _⦋n⦌ → Prop) (n : ℕ)
    (x : S _⦋n⦌) :
    S.ιChainComplex x ≫ projF S R P n = if P n x then S.ιChainComplex x else 0 :=
  (S.isColimitChainComplexXCofan R n).fac _ ⟨x⟩

open Classical in
def proj (S : SSet.{0}) (R : ModuleCat.{0} ℝ) (P : ∀ n : ℕ, S _⦋n⦌ → Prop)
    (hP : ∀ (n : ℕ) (x : S _⦋n + 1⦌) (i : Fin (n + 2)), P n (S.δ i x) ↔ P (n + 1) x) :
    S.chainComplex R ⟶ S.chainComplex R where
  f := projF S R P
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    apply SSet.chainComplex_hom_ext
    intro x
    rw [reassoc_of% (ι_projF S R P (j + 1) x), SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    by_cases hx : P (j + 1) x
    · rw [if_pos hx, SSet.ιChainComplex_d]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp, ι_projF, if_pos ((hP j x i).2 hx)]
    · rw [if_neg hx, zero_comp]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Preadditive.zsmul_comp, ι_projF, if_neg (fun h => hx ((hP j x i).1 h)), smul_zero]


lemma sum_proj (S : SSet.{0}) (R : ModuleCat.{0} ℝ) {ι : Type} [Fintype ι]
    (P : ι → ∀ n : ℕ, S _⦋n⦌ → Prop)
    (hP : ∀ c (n : ℕ) (x : S _⦋n + 1⦌) (i : Fin (n + 2)), P c n (S.δ i x) ↔ P c (n + 1) x)
    (hex : ∀ (n : ℕ) (x : S _⦋n⦌), ∃! c, P c n x) :
    ∑ c, proj S R (P c) (hP c) = 𝟙 _ := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro x
  have hsum : (∑ c, proj S R (P c) (hP c)).f n = ∑ c, (proj S R (P c) (hP c)).f n :=
    (HomologicalComplex.eval (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) n).map_sum
      (fun c => proj S R (P c) (hP c)) Finset.univ
  rw [hsum, Preadditive.comp_sum, HomologicalComplex.id_f, Category.comp_id]
  obtain ⟨c, hc, huniq⟩ := hex n x
  rw [Finset.sum_eq_single c]
  · exact (ι_projF S R (P c) n x).trans (if_pos hc)
  · intro c' _ hne
    exact (ι_projF S R (P c') n x).trans (if_neg fun h => hne (huniq c' h))
  · intro h
    exact absurd (Finset.mem_univ c) h

lemma proj_comp_map (S : SSet.{0}) (R : ModuleCat.{0} ℝ) (P : ∀ n : ℕ, S _⦋n⦌ → Prop)
    (hP : ∀ (n : ℕ) (x : S _⦋n + 1⦌) (i : Fin (n + 2)), P n (S.δ i x) ↔ P (n + 1) x)
    (E : S ⟶ S) (hE : ∀ (n : ℕ) (x : S _⦋n⦌), P n x → E.app _ x = x) :
    proj S R P hP ≫ SSet.chainComplexMap E R = proj S R P hP := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro x
  rw [HomologicalComplex.comp_f]
  change S.ιChainComplex x ≫ projF S R P n ≫ _ = S.ιChainComplex x ≫ projF S R P n
  rw [reassoc_of% (ι_projF S R P n x), ι_projF]
  by_cases hx : P n x
  · rw [if_pos hx, SSet.ι_chainComplexMap_f, hE n x hx]
  · rw [if_neg hx, zero_comp]

lemma homology_decomp (S : SSet.{0}) (R : ModuleCat.{0} ℝ) {ι : Type} [Fintype ι]
    (P : ι → ∀ n : ℕ, S _⦋n⦌ → Prop)
    (hP : ∀ c (n : ℕ) (x : S _⦋n + 1⦌) (i : Fin (n + 2)), P c n (S.δ i x) ↔ P c (n + 1) x)
    (hex : ∀ (n : ℕ) (x : S _⦋n⦌), ∃! c, P c n x)
    (E : ι → (S ⟶ S)) (hE : ∀ c (n : ℕ) (x : S _⦋n⦌), P c n x → (E c).app _ x = x) (k : ℕ) :
    ∑ c, HomologicalComplex.homologyMap (proj S R (P c) (hP c)) k ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (E c) R) k = 𝟙 _ := by
  have h1 : ∀ c, HomologicalComplex.homologyMap (proj S R (P c) (hP c)) k ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (E c) R) k =
      HomologicalComplex.homologyMap (proj S R (P c) (hP c)) k := fun c => by
    rw [← HomologicalComplex.homologyMap_comp, proj_comp_map S R (P c) (hP c) (E c) (hE c)]
  simp_rw [h1]
  have h2 := congrArg (fun f => HomologicalComplex.homologyMap f k) (sum_proj S R P hP hex)
  simp only [HomologicalComplex.homologyMap_id] at h2
  rw [← h2]
  exact ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) _ k).map_sum _ _).symm


section Top

def retr {ι : Type} [DecidableEq ι] (X : ι → Type) [∀ c, TopologicalSpace (X c)]
    [∀ c, Nonempty (X c)] (c : ι) : C((Σ c, X c), X c) :=
  ⟨fun p => if h : p.1 = c then h ▸ p.2 else Classical.arbitrary _, by
    refine continuous_sigma fun c' => ?_
    by_cases h : c' = c
    · subst h
      simp only [dite_true]
      exact continuous_id
    · simp only [h, dite_false]
      exact continuous_const⟩

lemma sigmaMk_retr {ι : Type} [DecidableEq ι] (X : ι → Type) [∀ c, TopologicalSpace (X c)]
    [∀ c, Nonempty (X c)] (c : ι) (p : Σ c, X c) (h : p.1 = c) :
    (⟨c, retr X c p⟩ : Σ c, X c) = p := by
  obtain ⟨c', x⟩ := p
  obtain rfl : c' = c := h
  simp [retr]

lemma simplex_fst_const {ι : Type} (X : ι → Type) [∀ c, TopologicalSpace (X c)] {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), (Σ c, X c)))
    (z z' : stdSimplex ℝ (Fin (n + 1))) : (f z).1 = (f z').1 := by
  have hcl : IsClopen ((fun w => f w) ⁻¹' (Sigma.fst ⁻¹' {(f z').1})) := by
    constructor
    · have h1 : IsOpen ((fun w => f w) ⁻¹' (Sigma.fst ⁻¹' {(f z').1}ᶜ)) :=
        (isOpen_sigma_fst_preimage _).preimage f.continuous
      exact ⟨h1⟩
    · exact (isOpen_sigma_fst_preimage {(f z').1}).preimage f.continuous
  have := hcl.eq_univ ⟨z', rfl⟩
  exact (Set.eq_univ_iff_forall.1 this) z

theorem sigma_h1_span {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Type)
    [∀ c, TopologicalSpace (X c)] [∀ c, Nonempty (X c)] (α : realH1 (Σ c, X c)) :
    α ∈ ⨆ c, LinearMap.range (realH1Map (ContinuousMap.sigmaMk c : C(X c, Σ c, X c))) := by
  let T : TopCat.{0} := TopCat.of (Σ c, X c)
  let S : SSet.{0} := TopCat.toSSet.obj T
  let R : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let P : ι → ∀ n : ℕ, S _⦋n⦌ → Prop := fun c n x => ∀ z, (T.toSSetObjEquiv _ x z).1 = c
  let e : ι → C((Σ c, X c), (Σ c, X c)) := fun c => (ContinuousMap.sigmaMk c).comp (retr X c)
  let E : ι → (S ⟶ S) := fun c => TopCat.toSSet.map (TopCat.ofHom (e c))
  have hP : ∀ c (n : ℕ) (x : S _⦋n + 1⦌) (i : Fin (n + 2)), P c n (S.δ i x) ↔ P c (n + 1) x := by
    intro c n x i
    constructor
    · intro h z
      have z0 : stdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
      rw [simplex_fst_const X (T.toSSetObjEquiv _ x) z (stdSimplex.map i.succAbove z0)]
      exact h z0
    · intro h z
      exact h _
  have hex : ∀ (n : ℕ) (x : S _⦋n⦌), ∃! c, P c n x := by
    intro n x
    have z0 : stdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
    refine ⟨(T.toSSetObjEquiv _ x z0).1, fun z => simplex_fst_const X _ z z0, fun c hc => ?_⟩
    exact (hc z0).symm
  have hE : ∀ c (n : ℕ) (x : S _⦋n⦌), P c n x → (E c).app _ x = x := by
    intro c n x hx
    apply (T.toSSetObjEquiv _).injective
    ext z : 1
    exact sigmaMk_retr X c _ (hx z)
  have key := homology_decomp S R P hP hex E hE 1
  obtain ⟨θ, hθ⟩ : ∃ θ : ι → (realH1 (Σ c, X c) ⟶ realH1 (Σ c, X c)),
      ∑ c, θ c ≫ ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom (e c)) = 𝟙 (realH1 (Σ c, X c)) :=
    ⟨fun c => HomologicalComplex.homologyMap (proj S R (P c) (hP c)) 1, key⟩
  have key2 := congrArg (fun f => f.hom α) hθ
  simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply] at key2
  rw [← key2]
  refine Submodule.sum_mem _ fun c _ => ?_
  refine Submodule.mem_iSup_of_mem c ?_
  have hcomp : realH1Map (e c) = realH1Map (ContinuousMap.sigmaMk c) ∘ₗ realH1Map (retr X c) :=
    realH1Map_comp _ _
  exact ⟨realH1Map (retr X c) ((θ c).hom α), (LinearMap.congr_fun hcomp _).symm⟩

end Top

end

end GivenExample

end

section
open CategoryTheory Limits AlgebraicTopology

namespace GivenExample

noncomputable section

lemma realH1Map_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) : realH1Map f = realH1Map g :=
  congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{0} ℝ)
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℝ ℝ) 1)

lemma realH1_subsingleton_of_tot_disc (D : Type) [TopologicalSpace D] [TotallyDisconnectedSpace D] :
    Subsingleton (realH1 D) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℝ) 1
      (ModuleCat.of ℝ ℝ) (TopCat.of D) one_ne_zero)

lemma realH1_subsingleton_of_factor {X : Type} [TopologicalSpace X] (D : Type) [TopologicalSpace D]
    [TotallyDisconnectedSpace D] (f : C(X, D)) (g : C(D, X))
    (h : realH1Map (g.comp f) = LinearMap.id) : Subsingleton (realH1 X) := by
  have := realH1_subsingleton_of_tot_disc D
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : realH1 X, z = realH1Map g (realH1Map f z) := fun z => by
    have := LinearMap.congr_fun h z
    rw [realH1Map_comp] at this
    exact this.symm
  rw [hx x, hx y, Subsingleton.elim (realH1Map f x) (realH1Map f y)]

def lineHomotopy {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (f g : C(s, s))
    (h : ∀ (y : s) (t : unitInterval), (1 - (t : ℝ)) • (f y : E) + (t : ℝ) • (g y : E) ∈ s) :
    f.Homotopy g where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E), h p.2 p.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  map_zero_left y := by
    apply Subtype.ext
    simp
  map_one_left y := by
    apply Subtype.ext
    simp

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

abbrev EN (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

def bv {N : ℕ} (i : Fin N) : EN N := EuclideanSpace.single i (1 : ℝ)

lemma bv_apply {N : ℕ} (i j : Fin N) : (bv i : EN N) j = if j = i then 1 else 0 := by
  simp only [bv, PiLp.single_apply]

lemma bv_injective {N : ℕ} : Function.Injective (bv : Fin N → EN N) := by
  intro i j h
  have := congrArg (fun y : EN N => y i) h
  simp only [bv_apply, if_true] at this
  by_contra hne
  rw [if_neg hne] at this
  exact one_ne_zero this

lemma sum_smul_bv {N : ℕ} (y : EN N) : ∑ i, y i • (bv i : EN N) = y := by
  ext j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, bv_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma affineIndependent_bv {N : ℕ} : AffineIndependent ℝ (bv : Fin N → EN N) := by
  have hli : LinearIndependent ℝ (bv : Fin N → EN N) := by
    have h := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.linearIndependent
    have h2 : (bv : Fin N → EN N) = ⇑(EuclideanSpace.basisFun (Fin N) ℝ).toBasis := by
      funext i
      simp only [bv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [h2]
    exact h
  exact hli.affineIndependent

def hullSet {N : ℕ} (s : Finset (Fin N)) : Set (EN N) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i, i ∉ s → y i = 0}

lemma hullSet_mono {N : ℕ} {s t : Finset (Fin N)} (h : s ⊆ t) : hullSet s ⊆ hullSet t :=
  fun _ hy => ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i fun his => hi (h his)⟩

lemma convex_hullSet {N : ℕ} (s : Finset (Fin N)) : Convex ℝ (hullSet s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi, mul_zero,
      add_zero]

lemma bv_mem_hullSet {N : ℕ} {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s) :
    (bv i : EN N) ∈ hullSet s := by
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · rw [bv_apply]; split_ifs <;> norm_num
  · simp only [bv_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [bv_apply, if_neg]; rintro rfl; exact hj hi

open Classical in
lemma convexHull_image_bv {N : ℕ} (s : Finset (Fin N)) :
    convexHull ℝ ((s.image bv : Finset (EN N)) : Set (EN N)) = hullSet s := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_hullSet s)
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact bv_mem_hullSet hi
  · intro y hy
    have hsum : y = ∑ i ∈ s, y i • (bv i : EN N) := by
      conv_lhs => rw [← sum_smul_bv y]
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      rw [hy.2.2 i hi, zero_smul]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hy.1 i) ?_ (fun i hi => ?_)
    · rw [← hy.2.1]
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      exact hy.2.2 i hi
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))

def triSet {N : ℕ} (t : Fin N × Fin N × Fin N) : Finset (Fin N) := {t.1, t.2.1, t.2.2}

def absC {N : ℕ} (T : List (Fin N × Fin N × Fin N)) : PreAbstractSimplicialComplex (Fin N) where
  faces := {a | a.Nonempty ∧ ∃ t ∈ T, a ⊆ triSet t}
  isRelLowerSet_faces := fun {_} ha => ⟨ha.1, fun _ hba hb =>
    ⟨hb, ha.2.imp fun _ h => ⟨h.1, hba.trans h.2⟩⟩⟩

open Classical in
def cplx {N : ℕ} (T : List (Fin N × Fin N × Fin N)) : SimplicialComplex ℝ (EN N) :=
  SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) ((absC T).map bv) (by
    refine affineIndependent_bv.range.mono fun x hx => ?_
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨_, ⟨a, _, rfl⟩, hx⟩ := hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i, rfl⟩)

def bvEmb {N : ℕ} : Fin N ↪ EN N := ⟨bv, bv_injective⟩

lemma mem_cplx_faces {N : ℕ} {T : List (Fin N × Fin N × Fin N)} {s : Finset (EN N)} :
    s ∈ (cplx T).faces ↔ ∃ a : Finset (Fin N), (a.Nonempty ∧ ∃ t ∈ T, a ⊆ triSet t) ∧
      s = a.map bvEmb := by
  classical
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (Finset.map_eq_image bvEmb a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (Finset.map_eq_image bvEmb a).symm⟩

lemma convexHull_map_bv {N : ℕ} (s : Finset (Fin N)) :
    convexHull ℝ ((s.map bvEmb : Finset (EN N)) : Set (EN N)) = hullSet s := by
  classical
  rw [Finset.map_eq_image]
  exact convexHull_image_bv s

lemma cplx_faces_finite {N : ℕ} (T : List (Fin N × Fin N × Fin N)) : (cplx T).faces.Finite := by
  classical
  exact (Set.toFinite (absC T).faces).image _

lemma triSet_nonempty {N : ℕ} (t : Fin N × Fin N × Fin N) : (triSet t).Nonempty :=
  ⟨t.1, by simp only [triSet, Finset.mem_insert, true_or]⟩

lemma mem_cplx_space {N : ℕ} {T : List (Fin N × Fin N × Fin N)} {y : EN N} :
    y ∈ (cplx T).space ↔ ∃ t ∈ T, y ∈ hullSet (triSet t) := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨a, ⟨_, t, ht, hat⟩, rfl⟩ := mem_cplx_faces.1 hs
    rw [convexHull_map_bv] at hy
    exact ⟨t, ht, hullSet_mono hat hy⟩
  · rintro ⟨t, ht, hy⟩
    refine ⟨(triSet t).map bvEmb,
      mem_cplx_faces.2 ⟨triSet t, ⟨triSet_nonempty t, t, ht, subset_rfl⟩, rfl⟩, ?_⟩
    rw [convexHull_map_bv]
    exact hy

lemma mem_cplx_vertices {N : ℕ} {T : List (Fin N × Fin N × Fin N)} {x : EN N} :
    x ∈ (cplx T).vertices ↔ ∃ v, (∃ t ∈ T, v ∈ triSet t) ∧ x = bv v := by
  rw [mem_vertices, mem_cplx_faces]
  constructor
  · rintro ⟨a, ⟨⟨v, hv⟩, t, ht, hat⟩, hx⟩
    refine ⟨v, ⟨t, ht, hat hv⟩, ?_⟩
    have : bv v ∈ a.map bvEmb := Finset.mem_map_of_mem bvEmb hv
    rw [← hx, Finset.mem_singleton] at this
    exact this.symm
  · rintro ⟨v, ⟨t, ht, hvt⟩, rfl⟩
    exact ⟨{v}, ⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.2 hvt⟩,
      show ({bv v} : Finset (EN N)) = Finset.map bvEmb {v} from (Finset.map_singleton bvEmb v).symm⟩

lemma mem_link_faces {N : ℕ} [DecidableEq (EN N)] {T : List (Fin N × Fin N × Fin N)} {v : Fin N}
    {s : Finset (EN N)} :
    s ∈ ((cplx T).link {bv v}).faces ↔ ∃ a : Finset (Fin N), a.Nonempty ∧ v ∉ a ∧
      (∃ t ∈ T, insert v a ⊆ triSet t) ∧ s = a.map bvEmb := by
  constructor
  · rintro ⟨hs, hdisj, hun⟩
    obtain ⟨a, ⟨hane, -⟩, rfl⟩ := mem_cplx_faces.1 hs
    obtain ⟨c, ⟨-, t, ht, hct⟩, hc⟩ := mem_cplx_faces.1 hun
    have hva : v ∉ a := fun h =>
      (Finset.disjoint_singleton_left.1 hdisj) (Finset.mem_map_of_mem bvEmb h)
    refine ⟨a, hane, hva, ⟨t, ht, ?_⟩, rfl⟩
    have hins : (insert v a).map bvEmb = c.map bvEmb := by
      rw [← hc, Finset.map_insert, Finset.insert_eq]
      rfl
    rw [Finset.map_inj] at hins
    rw [hins]
    exact hct
  · rintro ⟨a, hane, hva, ⟨t, ht, hins⟩, rfl⟩
    refine ⟨mem_cplx_faces.2 ⟨a, ⟨hane, t, ht, (Finset.subset_insert v a).trans hins⟩, rfl⟩, ?_, ?_⟩
    · rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 h
      exact hva (bv_injective hwv ▸ hw)
    · refine mem_cplx_faces.2 ⟨insert v a, ⟨Finset.insert_nonempty v a, t, ht, hins⟩, ?_⟩
      rw [Finset.map_insert, Finset.insert_eq]
      rfl

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Graph

variable {V : Type} {F : Type} [AddCommGroup F] [Module ℝ F]

def gFaces (edge : V → V → Prop) (q : V → F) : Set (Finset F) :=
  {s | (∃ v, (s : Set F) = {q v}) ∨ ∃ v w, edge v w ∧ (s : Set F) = {q v, q w}}

omit [AddCommGroup F] [Module ℝ F] in
lemma gFaces_hull_sub {edge : V → V → Prop} {q : V → F}
    (hnb : ∀ v, ∃ w, edge v w ∨ edge w v) {s : Finset F} (hs : s ∈ gFaces edge q) :
    ∃ v w, edge v w ∧ (s : Set F) ⊆ {q v, q w} := by
  rcases hs with ⟨v, hv⟩ | ⟨v, w, hvw, hs⟩
  · obtain ⟨w, hw | hw⟩ := hnb v
    · exact ⟨v, w, hw, by rw [hv]; simp⟩
    · exact ⟨w, v, hw, by rw [hv]; simp⟩
  · exact ⟨v, w, hvw, hs.le⟩

def graphComplex (edge : V → V → Prop) (q : V → F)
    (hne : ∀ v w, edge v w → q v ≠ q w)
    (hnb : ∀ v, ∃ w, edge v w ∨ edge w v)
    (hint : ∀ v w v' w', edge v w → edge v' w' → ∀ z ∈ segment ℝ (q v) (q w),
      z ∈ segment ℝ (q v') (q w') →
        ({q v, q w} : Set F) = {q v', q w'} ∨ (z ∈ ({q v, q w} : Set F) ∧ z ∈ ({q v', q w'} : Set F))) :
    SimplicialComplex ℝ F where
  faces := gFaces edge q
  isRelLowerSet_faces := by
    intro s hs
    have hsne : s.Nonempty := by
      rcases hs with ⟨v, hv⟩ | ⟨v, w, -, hs⟩
      · exact Finset.coe_nonempty.1 (hv ▸ Set.singleton_nonempty _)
      · exact Finset.coe_nonempty.1 (hs ▸ Set.insert_nonempty _ _)
    refine ⟨hsne, fun t hts htne => ?_⟩
    have hts' : (t : Set F) ⊆ s := Finset.coe_subset.2 hts
    have htne' : (t : Set F).Nonempty := Finset.coe_nonempty.2 htne
    rcases hs with ⟨v, hv⟩ | ⟨v, w, hvw, hs⟩
    · left
      refine ⟨v, ?_⟩
      rw [hv] at hts'
      exact (Set.subset_singleton_iff_eq.1 hts').resolve_left htne'.ne_empty
    · rw [hs, Set.subset_pair_iff_eq] at hts'
      rcases hts' with h | h | h | h
      · exact absurd h htne'.ne_empty
      · exact Or.inl ⟨v, h⟩
      · exact Or.inl ⟨w, h⟩
      · exact Or.inr ⟨v, w, hvw, h⟩
  indep := by
    intro s hs
    rcases hs with ⟨v, hv⟩ | ⟨v, w, hvw, hs⟩
    · have : Subsingleton (s : Set F) := by
        rw [hv]; infer_instance
      exact affineIndependent_of_subsingleton ℝ _
    · have h1 : AffineIndependent ℝ (fun x : Set.range ![q v, q w] => (x : F)) :=
        (affineIndependent_of_ne ℝ (hne v w hvw)).range
      have h2 : (s : Set F) ⊆ Set.range ![q v, q w] := by
        rw [hs]
        rintro x (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      exact h1.mono h2
  inter_subset_convexHull := by
    intro s t hs ht x ⟨hxs, hxt⟩
    have key : (s : Set F) = t ∨ (x ∈ (s : Set F) ∧ x ∈ (t : Set F)) := by
      obtain ⟨v, w, hvw, hsub⟩ := gFaces_hull_sub hnb hs
      obtain ⟨v', w', hvw', hsub'⟩ := gFaces_hull_sub hnb ht
      have hx1 : x ∈ segment ℝ (q v) (q w) := by
        rw [← convexHull_pair]; exact convexHull_mono hsub hxs
      have hx2 : x ∈ segment ℝ (q v') (q w') := by
        rw [← convexHull_pair]; exact convexHull_mono hsub' hxt
      have hmem : ∀ {u : Finset F}, u ∈ gFaces edge q → ∀ a b, edge a b → (u : Set F) ⊆ {q a, q b} →
          x ∈ convexHull ℝ (u : Set F) → (x ∈ ({q a, q b} : Set F)) → x ∈ (u : Set F) := by
        intro u hu a b hab husub hxu hxab
        rcases hu with ⟨c, hc⟩ | ⟨c, d, hcd, hu⟩
        · rw [hc, convexHull_singleton] at hxu
          rw [hc]; exact hxu
        · have hcne := hne c d hcd
          have h1 : q c = q a ∨ q c = q b := husub (by rw [hu]; exact Or.inl rfl)
          have h2 : q d = q a ∨ q d = q b := husub (by rw [hu]; exact Or.inr rfl)
          have hx' : x = q a ∨ x = q b := hxab
          rw [hu]
          show x = q c ∨ x = q d
          rcases hx' with hx' | hx' <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            first
              | exact absurd (h1.trans h2.symm) hcne
              | exact Or.inl (hx'.trans h1.symm)
              | exact Or.inr (hx'.trans h2.symm)
      rcases hint v w v' w' hvw hvw' x hx1 hx2 with heq | ⟨h1, h2⟩
      ·
        by_cases hst : (s : Set F) = t
        · exact Or.inl hst
        · right
          have hsub2 : (t : Set F) ⊆ {q v, q w} := heq ▸ hsub'
          have hvert : ∀ {u u' : Finset F}, u ∈ gFaces edge q → u' ∈ gFaces edge q →
              (u : Set F) ⊆ {q v, q w} → (u' : Set F) ⊆ {q v, q w} → (u : Set F) ≠ u' →
              x ∈ convexHull ℝ (u : Set F) → x ∈ convexHull ℝ (u' : Set F) →
              (∃ c, (u : Set F) = {q c}) → x ∈ (u : Set F) ∧ x ∈ (u' : Set F) := by
            intro u u' hu hu' husub husub' _ hxu hxu' ⟨c, hc⟩
            have hxc : x = q c := by
              rw [hc, convexHull_singleton] at hxu; exact hxu
            have hcu : x ∈ (u : Set F) := by rw [hc]; exact hxc
            refine ⟨hcu, hmem hu' v w hvw husub' hxu' (husub hcu)⟩
          have hpair : ∀ {u : Finset F}, u ∈ gFaces edge q → (u : Set F) ⊆ {q v, q w} →
              (∃ c, (u : Set F) = {q c}) ∨ (u : Set F) = {q v, q w} := by
            intro u hu husub
            rcases hu with ⟨c, hc⟩ | ⟨c, d, hcd, hu⟩
            · exact Or.inl ⟨c, hc⟩
            · right
              have hcne := hne c d hcd
              have h1 : q c = q v ∨ q c = q w := husub (by rw [hu]; exact Or.inl rfl)
              have h2 : q d = q v ∨ q d = q w := husub (by rw [hu]; exact Or.inr rfl)
              rw [hu]
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact absurd (h1.trans h2.symm) hcne
              · rw [h1, h2]
              · rw [h1, h2, Set.pair_comm]
              · exact absurd (h1.trans h2.symm) hcne
          rcases hpair hs hsub with hsv | hsp
          · exact hvert hs ht hsub hsub2 hst hxs hxt hsv
          · rcases hpair ht hsub2 with htv | htp
            · exact (hvert ht hs hsub2 hsub (Ne.symm hst) hxt hxs htv).symm
            · exact absurd (hsp.trans htp.symm) hst
      · exact Or.inr ⟨hmem hs v w hvw hsub hxs h1, hmem ht v' w' hvw' hsub' hxt h2⟩
    rcases key with h | ⟨h1, h2⟩
    · rw [← h, Set.inter_self]; exact hxs
    · exact subset_convexHull ℝ _ ⟨h1, h2⟩

end Graph

section PLX

def lerp {M : Type} [AddCommGroup M] [Module ℝ M] (a b : M) (l : ℝ) : M := a + l • (b - a)

lemma lerp_swap {M : Type} [AddCommGroup M] [Module ℝ M] (a b : M) (l : ℝ) :
    lerp b a (1 - l) = lerp a b l := by
  simp only [lerp]
  module

lemma lerp_zero {M : Type} [AddCommGroup M] [Module ℝ M] (a b : M) : lerp a b 0 = a := by
  simp only [lerp, zero_smul, add_zero]

lemma lerp_mem_segment {M : Type} [AddCommGroup M] [Module ℝ M] (a b : M) {l : ℝ} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) : lerp a b l ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨l, ⟨h0, h1⟩, rfl⟩

variable {V E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

omit [AddCommGroup E] [Module ℝ E] in
lemma gFaces_rep {edge : V → V → Prop} {q : V → F} (hnb : ∀ v, ∃ w, edge v w ∨ edge w v)
    {s : Finset F} (hs : s ∈ gFaces edge q) {z : F} (hz : z ∈ convexHull ℝ (s : Set F)) :
    ∃ v w l, (edge v w ∨ edge w v) ∧ 0 ≤ l ∧ l ≤ 1 ∧ z = lerp (q v) (q w) l := by
  rcases hs with ⟨v, hv⟩ | ⟨v, w, hvw, hs⟩
  · rw [hv, convexHull_singleton] at hz
    obtain ⟨w, hw⟩ := hnb v
    exact ⟨v, w, 0, hw, le_rfl, zero_le_one, by rw [lerp_zero]; exact hz⟩
  · rw [hs, convexHull_pair, segment_eq_image'] at hz
    obtain ⟨l, ⟨h0, h1⟩, rfl⟩ := hz
    exact ⟨v, w, l, Or.inl hvw, h0, h1, rfl⟩

theorem plEquiv_of_graph [Nonempty V] (edge : V → V → Prop) (P : V → E) (q : V → F)
    (K : SimplicialComplex ℝ E) (L T : SimplicialComplex ℝ F)
    (hK : K.faces = gFaces edge P) (hT : T.faces = gFaces edge q)
    (hKf : K.faces.Finite) (hLf : L.faces.Finite) (hTf : T.faces.Finite) (hTL : T.space = L.space)
    (hq : Function.Injective q) (hne : ∀ v w, edge v w → v ≠ w)
    (hnb : ∀ v, ∃ w, edge v w ∨ edge w v)
    (G : E →ₗ[ℝ] F) (hG : ∀ v, G (P v) = q v)
    (hψ : ∀ d : F, d ≠ 0 → ∃ ψ : F →ₗ[ℝ] ℝ, ψ d = 1) :
    Nonempty (PLEquiv K L) := by
  classical
  have hsne : ∀ v w, (edge v w ∨ edge w v) → q v ≠ q w := by
    intro v w h hqq
    rcases h with h | h
    · exact hne v w h (hq hqq)
    · exact hne w v h (hq hqq).symm
  have hTpair : ∀ v w, (edge v w ∨ edge w v) → ∃ s ∈ T.faces, (s : Set F) = {q v, q w} := by
    intro v w h
    rcases h with h | h
    · exact ⟨{q v, q w}, hT ▸ Or.inr ⟨v, w, h, Finset.coe_pair⟩, Finset.coe_pair⟩
    · exact ⟨{q w, q v}, hT ▸ Or.inr ⟨w, v, h, Finset.coe_pair⟩,
        Finset.coe_pair.trans (Set.pair_comm _ _)⟩
  have hKpair : ∀ v w, (edge v w ∨ edge w v) → ∃ s ∈ K.faces, (s : Set E) = {P v, P w} := by
    intro v w h
    rcases h with h | h
    · exact ⟨{P v, P w}, hK ▸ Or.inr ⟨v, w, h, Finset.coe_pair⟩, Finset.coe_pair⟩
    · exact ⟨{P w, P v}, hK ▸ Or.inr ⟨w, v, h, Finset.coe_pair⟩,
        Finset.coe_pair.trans (Set.pair_comm _ _)⟩
  have hzero : ∀ (a b : F) (l : ℝ), a ≠ b → lerp a b l = a → l = 0 := by
    intro a b l hab h
    have h2 : l • (b - a) = 0 := by
      simp only [lerp] at h
      exact add_eq_left.1 h
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.1 h3).symm hab
  have key' : ∀ (z : F) (v w w' : V) (l l' : ℝ), (edge v w ∨ edge w v) → (edge v w' ∨ edge w' v) →
      0 ≤ l → l ≤ 1 → 0 ≤ l' → l' ≤ 1 → z = lerp (q v) (q w) l → z = lerp (q v) (q w') l' →
      lerp (P v) (P w) l = lerp (P v) (P w') l' := by
    intro z v w w' l l' hvw hvw' hl0 hl1 hl0' hl1' hz hz'
    by_cases hww : w = w'
    · subst hww
      have h2 : (l - l') • (q w - q v) = 0 := by
        have h3 := hz.symm.trans hz'
        simp only [lerp] at h3
        rw [sub_smul]
        exact sub_eq_zero.2 (add_left_cancel h3)
      rcases smul_eq_zero.1 h2 with h | h
      · rw [sub_eq_zero.1 h]
      · exact absurd (sub_eq_zero.1 h).symm (hsne v w hvw)
    · obtain ⟨s, hs, hsc⟩ := hTpair v w hvw
      obtain ⟨t, ht, htc⟩ := hTpair v w' hvw'
      have hzs : z ∈ convexHull ℝ (s : Set F) := by
        rw [hsc, convexHull_pair, hz]
        exact lerp_mem_segment _ _ hl0 hl1
      have hzt : z ∈ convexHull ℝ (t : Set F) := by
        rw [htc, convexHull_pair, hz']
        exact lerp_mem_segment _ _ hl0' hl1'
      have hz2 := T.inter_subset_convexHull hs ht ⟨hzs, hzt⟩
      have hint : (s : Set F) ∩ t = {q v} := by
        rw [hsc, htc]
        ext x
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : x = q v ∨ x = q w := h1
          have h2' : x = q v ∨ x = q w' := h2
          rcases h1' with h1' | h1'
          · exact h1'
          · rcases h2' with h2' | h2'
            · exact h2'
            · exact absurd (hq (h1'.symm.trans h2')) hww
        · intro hx
          have hx' : x = q v := hx
          exact ⟨Or.inl hx', Or.inl hx'⟩
      rw [hint, convexHull_singleton] at hz2
      have hz2' : z = q v := hz2
      have hl : l = 0 := hzero _ _ l (hsne v w hvw) (hz.symm.trans hz2')
      have hl' : l' = 0 := hzero _ _ l' (hsne v w' hvw') (hz'.symm.trans hz2')
      rw [hl, hl', lerp_zero, lerp_zero]
  have key : ∀ (z : F) (v w v' w' : V) (l l' : ℝ), (edge v w ∨ edge w v) →
      (edge v' w' ∨ edge w' v') → 0 ≤ l → l ≤ 1 → 0 ≤ l' → l' ≤ 1 → z = lerp (q v) (q w) l →
      z = lerp (q v') (q w') l' → lerp (P v) (P w) l = lerp (P v') (P w') l' := by
    intro z v w v' w' l l' hvw hvw' hl0 hl1 hl0' hl1' hz hz'
    obtain ⟨s, hs, hsc⟩ := hTpair v w hvw
    obtain ⟨t, ht, htc⟩ := hTpair v' w' hvw'
    have hzs : z ∈ convexHull ℝ (s : Set F) := by
      rw [hsc, convexHull_pair, hz]
      exact lerp_mem_segment _ _ hl0 hl1
    have hzt : z ∈ convexHull ℝ (t : Set F) := by
      rw [htc, convexHull_pair, hz']
      exact lerp_mem_segment _ _ hl0' hl1'
    have hz2 := T.inter_subset_convexHull hs ht ⟨hzs, hzt⟩
    obtain ⟨c, hcs, hct⟩ := convexHull_nonempty_iff.1 ⟨z, hz2⟩
    rw [hsc] at hcs
    rw [htc] at hct
    have hcs' : c = q v ∨ c = q w := hcs
    have hct' : c = q v' ∨ c = q w' := hct
    have hzs' : z = lerp (q w) (q v) (1 - l) := by rw [lerp_swap]; exact hz
    have hzt' : z = lerp (q w') (q v') (1 - l') := by rw [lerp_swap]; exact hz'
    rcases hcs' with h1 | h1 <;> rcases hct' with h2 | h2
    · obtain rfl : v = v' := hq (h1.symm.trans h2)
      exact key' z v w w' l l' hvw hvw' hl0 hl1 hl0' hl1' hz hz'
    · obtain rfl : v = w' := hq (h1.symm.trans h2)
      rw [key' z v w v' l (1 - l') hvw hvw'.symm hl0 hl1 (by linarith) (by linarith) hz hzt',
        lerp_swap]
    · obtain rfl : w = v' := hq (h1.symm.trans h2)
      rw [← lerp_swap (P v) (P w) l]
      exact key' z w v w' (1 - l) l' hvw.symm hvw' (by linarith) (by linarith) hl0' hl1' hzs' hz'
    · obtain rfl : w = w' := hq (h1.symm.trans h2)
      rw [← lerp_swap (P v) (P w) l, ← lerp_swap (P v') (P w) l']
      exact key' z w v v' (1 - l) (1 - l') hvw.symm hvw'.symm (by linarith) (by linarith)
        (by linarith) (by linarith) hzs' hzt'
  have hGlerp : ∀ v w l, G (lerp (P v) (P w) l) = lerp (q v) (q w) l := by
    intro v w l
    simp only [lerp, map_add, map_smul, map_sub, hG]
  have hsegT : ∀ v w l, (edge v w ∨ edge w v) → 0 ≤ l → l ≤ 1 → lerp (q v) (q w) l ∈ L.space := by
    intro v w l h h0 h1
    obtain ⟨s, hs, hsc⟩ := hTpair v w h
    rw [← hTL]
    refine convexHull_subset_space hs ?_
    rw [hsc, convexHull_pair]
    exact lerp_mem_segment _ _ h0 h1
  have hsegK : ∀ v w l, (edge v w ∨ edge w v) → 0 ≤ l → l ≤ 1 → lerp (P v) (P w) l ∈ K.space := by
    intro v w l h h0 h1
    obtain ⟨s, hs, hsc⟩ := hKpair v w h
    refine convexHull_subset_space hs ?_
    rw [hsc, convexHull_pair]
    exact lerp_mem_segment _ _ h0 h1
  have hrepK : ∀ y ∈ K.space, ∃ v w l, (edge v w ∨ edge w v) ∧ 0 ≤ l ∧ l ≤ 1 ∧
      y = lerp (P v) (P w) l := by
    intro y hy
    rw [mem_space_iff] at hy
    obtain ⟨s, hs, hys⟩ := hy
    rw [hK] at hs
    exact gFaces_rep hnb hs hys
  have hrepT : ∀ z ∈ L.space, ∃ r : V × V × ℝ, (edge r.1 r.2.1 ∨ edge r.2.1 r.1) ∧ 0 ≤ r.2.2 ∧
      r.2.2 ≤ 1 ∧ z = lerp (q r.1) (q r.2.1) r.2.2 := by
    intro z hz
    rw [← hTL, mem_space_iff] at hz
    obtain ⟨s, hs, hzs⟩ := hz
    rw [hT] at hs
    obtain ⟨v, w, l, h1, h2, h3, h4⟩ := gFaces_rep hnb hs hzs
    exact ⟨(v, w, l), h1, h2, h3, h4⟩
  choose! rep hrep using hrepT
  have hfwd : ∀ y : K.space, G (y : E) ∈ L.space := by
    intro y
    obtain ⟨v, w, l, h, h0, h1, hy⟩ := hrepK y y.2
    rw [hy, hGlerp]
    exact hsegT v w l h h0 h1
  have hinv : ∀ z : L.space, lerp (P (rep z).1) (P (rep z).2.1) (rep z).2.2 ∈ K.space := by
    intro z
    obtain ⟨h, h0, h1, -⟩ := hrep z z.2
    exact hsegK _ _ _ h h0 h1
  have hinv_eq : ∀ (z : L.space) (v w : V) (l : ℝ), (edge v w ∨ edge w v) → 0 ≤ l → l ≤ 1 →
      (z : F) = lerp (q v) (q w) l →
      lerp (P (rep z).1) (P (rep z).2.1) (rep z).2.2 = lerp (P v) (P w) l := by
    intro z v w l h h0 h1 hz
    obtain ⟨h', h0', h1', hz'⟩ := hrep z z.2
    exact key z _ _ v w _ l h' h h0' h1' h0 h1 hz' hz
  let e : K.space ≃ L.space :=
    { toFun := fun y => ⟨G (y : E), hfwd y⟩
      invFun := fun z => ⟨lerp (P (rep z).1) (P (rep z).2.1) (rep z).2.2, hinv z⟩
      left_inv := by
        intro y
        obtain ⟨v, w, l, h, h0, h1, hy⟩ := hrepK y y.2
        apply Subtype.ext
        have hGy : G (y : E) = lerp (q v) (q w) l := by rw [hy, hGlerp]
        have h2 := hinv_eq ⟨G (y : E), hfwd y⟩ v w l h h0 h1 hGy
        exact h2.trans hy.symm
      right_inv := by
        intro z
        obtain ⟨-, -, -, hz'⟩ := hrep z z.2
        apply Subtype.ext
        show G (lerp (P (rep z).1) (P (rep z).2.1) (rep z).2.2) = z
        rw [hGlerp]
        exact hz'.symm }
  refine ⟨{ toEquiv := e, isPLMap_toFun := ?_, isPLMap_invFun := ?_ }⟩
  · exact ⟨hKf, K, hKf, rfl, fun s _ => ⟨G.toAffineMap, fun x _ => rfl⟩⟩
  · refine ⟨hLf, T, hTf, hTL, fun s hs => ?_⟩
    rw [hT] at hs
    rcases hs with ⟨v, hv⟩ | ⟨v, w, hvw, hs⟩
    · refine ⟨AffineMap.const ℝ F (P v), fun x hx => ?_⟩
      rw [hv, convexHull_singleton] at hx
      obtain ⟨w, hw⟩ := hnb v
      have hx' : (x : F) = q v := hx
      have := hinv_eq x v w 0 hw le_rfl zero_le_one (by rw [lerp_zero]; exact hx')
      rw [lerp_zero] at this
      exact this
    · obtain ⟨ψ, hψ1⟩ := hψ (q w - q v) (sub_ne_zero.2 (hsne v w (Or.inl hvw)).symm)
      refine ⟨AffineMap.mk' (fun z => P v + ψ (z - q v) • (P w - P v)) (ψ.smulRight (P w - P v))
        (q v) (fun z => ?_), fun x hx => ?_⟩
      · simp only [sub_self, map_zero, zero_smul, add_zero, vsub_eq_sub, vadd_eq_add,
          LinearMap.smulRight_apply, add_comm]
      · rw [hs, convexHull_pair, segment_eq_image'] at hx
        obtain ⟨l, ⟨h0, h1⟩, hl⟩ := hx
        have hxl : (x : F) = lerp (q v) (q w) l := hl.symm
        have := hinv_eq x v w l (Or.inl hvw) h0 h1 hxl
        show lerp (P (rep x).1) (P (rep x).2.1) (rep x).2.2 = P v + ψ ((x : F) - q v) • (P w - P v)
        rw [this, hxl]
        simp only [lerp, add_sub_cancel_left, map_smul, hψ1, smul_eq_mul, mul_one]

end PLX

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Pt2

variable {ι : Type}

def pt2 (a b : ι) (τ : ℝ) : ι →₀ ℝ := Finsupp.single a (1 - τ) + Finsupp.single b τ

lemma pt2_apply_a {a b : ι} (hab : a ≠ b) (τ : ℝ) : pt2 a b τ a = 1 - τ := by
  simp only [pt2, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab,
    add_zero]

lemma pt2_apply_b {a b : ι} (hab : a ≠ b) (τ : ℝ) : pt2 a b τ b = τ := by
  simp only [pt2, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.symm,
    zero_add]

lemma pt2_apply_c {a b c : ι} (hca : c ≠ a) (hcb : c ≠ b) (τ : ℝ) : pt2 a b τ c = 0 := by
  simp only [pt2, Finsupp.add_apply, Finsupp.single_eq_of_ne hca, Finsupp.single_eq_of_ne hcb,
    add_zero]

lemma eq_pt2 {a b : ι} (hab : a ≠ b) {z : ι →₀ ℝ} {τ : ℝ} (h1 : z a = 1 - τ) (h2 : z b = τ)
    (h3 : ∀ c, c ≠ a → c ≠ b → z c = 0) : z = pt2 a b τ := by
  ext c
  by_cases hca : c = a
  · subst hca; rw [h1, pt2_apply_a hab]
  · by_cases hcb : c = b
    · subst hcb; rw [h2, pt2_apply_b hab]
    · rw [h3 c hca hcb, pt2_apply_c hca hcb]

lemma mem_segment_pt2 {a b : ι} (hab : a ≠ b) {α β : ℝ} (hαβ : α ≤ β) (z : ι →₀ ℝ) :
    z ∈ segment ℝ (pt2 a b α) (pt2 a b β) ↔
      z a = 1 - z b ∧ α ≤ z b ∧ z b ≤ β ∧ ∀ c, c ≠ a → c ≠ b → z c = 0 := by
  constructor
  · rw [segment_eq_image']
    rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hb : (pt2 a b α + θ • (pt2 a b β - pt2 a b α)) b = α + θ * (β - α) := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, pt2_apply_b hab,
        smul_eq_mul]
    have ha : (pt2 a b α + θ • (pt2 a b β - pt2 a b α)) a = 1 - α + θ * ((1 - β) - (1 - α)) := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, pt2_apply_a hab,
        smul_eq_mul]
    refine ⟨by rw [ha, hb]; ring, ?_, ?_, fun c hca hcb => ?_⟩
    · rw [hb]; nlinarith [mul_nonneg h0 (sub_nonneg.2 hαβ)]
    · rw [hb]; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hαβ)]
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, pt2_apply_c hca hcb,
        sub_self, smul_zero, add_zero]
  · rintro ⟨h1, h2, h3, h4⟩
    rcases eq_or_lt_of_le hαβ with hαβ' | hαβ'
    · subst hαβ'
      have : z = pt2 a b α := eq_pt2 hab (by rw [h1, le_antisymm h3 h2]) (le_antisymm h3 h2) h4
      rw [this]
      exact left_mem_segment ℝ _ _
    · rw [segment_eq_image']
      have hpos : 0 < β - α := sub_pos.2 hαβ'
      obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (z b - α) / (β - α) := ⟨_, rfl⟩
      have hθ : θ * (β - α) = z b - α := by rw [hθdef]; exact div_mul_cancel₀ _ hpos.ne'
      have hθ0 : 0 ≤ θ := by rw [hθdef]; exact div_nonneg (sub_nonneg.2 h2) hpos.le
      have hθ1 : θ ≤ 1 := by rw [hθdef]; exact (div_le_one hpos).2 (by linarith)
      refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
      show pt2 a b α + θ • (pt2 a b β - pt2 a b α) = z
      ext c
      by_cases hca : c = a
      · subst hca
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, pt2_apply_a hab,
          smul_eq_mul]
        have h5 : θ * ((1 - β) - (1 - α)) = -(θ * (β - α)) := by ring
        rw [h5, hθ, h1]
        ring
      · by_cases hcb : c = b
        · subst hcb
          simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, pt2_apply_b hab,
            smul_eq_mul]
          rw [hθ]
          ring
        · simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
            pt2_apply_c hca hcb, sub_self, smul_zero, add_zero]
          exact (h4 c hca hcb).symm

end Pt2

end

end GivenExample

namespace GivenExample

noncomputable section

section VLin

variable {N : ℕ} {V : Type} [Fintype V] {F : Type} [AddCommGroup F] [Module ℝ F]

def coordL (j : Fin N) : EN N →ₗ[ℝ] ℝ where
  toFun y := y j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coordL_apply (j : Fin N) (y : EN N) : coordL j y = y j := rfl

def vlin (p : V → Fin N) (q : V → F) : EN N →ₗ[ℝ] F :=
  ∑ i : V, (coordL (p i)).smulRight (q i)

lemma vlin_apply (p : V → Fin N) (q : V → F) (y : EN N) :
    vlin p q y = ∑ i : V, y (p i) • q i := by
  simp only [vlin, LinearMap.sum_apply, LinearMap.smulRight_apply, coordL_apply]

lemma vlin_bv (p : V → Fin N) (q : V → F) (hp : Function.Injective p) (v : V) :
    vlin p q (bv (p v)) = q v := by
  classical
  rw [vlin_apply]
  simp only [bv_apply, hp.eq_iff, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end VLin

lemma finsupp_dual {ι : Type} (d : ι →₀ ℝ) (hd : d ≠ 0) : ∃ ψ : (ι →₀ ℝ) →ₗ[ℝ] ℝ, ψ d = 1 := by
  obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hd
  refine ⟨(d c)⁻¹ • Finsupp.lapply c, ?_⟩
  simp only [LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
  exact inv_mul_cancel₀ hc

lemma gFaces_finite {V F : Type} [Finite V] (edge : V → V → Prop) (q : V → F) :
    (gFaces edge q).Finite := by
  classical
  refine Set.Finite.subset (Set.toFinite (Set.range fun a : Finset V => a.image q)) ?_
  rintro s (⟨v, hv⟩ | ⟨v, w, -, hs⟩)
  · refine ⟨{v}, Finset.coe_injective ?_⟩
    rw [hv]; simp
  · refine ⟨{v, w}, Finset.coe_injective ?_⟩
    rw [hs]; simp

section TSeg

def qSeg (k : ℕ) (i : Fin (k + 1)) : Fin 2 →₀ ℝ := pt2 0 1 ((i : ℝ) / k)

def pEdge (k : ℕ) (i j : Fin (k + 1)) : Prop := i.val + 1 = j.val

lemma find_piece (m : ℕ) (hm : 0 < m) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ i : ℕ, i < m ∧ (i : ℝ) / m ≤ t ∧ t ≤ ((i : ℝ) + 1) / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rcases eq_or_lt_of_le h1 with ht | ht
  · refine ⟨m - 1, Nat.sub_lt hm one_pos, ?_, ?_⟩
    · rw [div_le_iff₀ hm', ht, one_mul]
      exact Nat.cast_le.2 (Nat.sub_le m 1)
    · rw [le_div_iff₀ hm', ht, one_mul]
      have h3 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        have h4 := Nat.sub_add_cancel hm
        exact_mod_cast h4
      linarith
  · have htm : 0 ≤ t * m := mul_nonneg h0 hm'.le
    refine ⟨⌊t * m⌋₊, (Nat.floor_lt htm).2 (by nlinarith), ?_, ?_⟩
    · rw [div_le_iff₀ hm']
      exact Nat.floor_le htm
    · rw [le_div_iff₀ hm']
      exact (Nat.lt_floor_add_one _).le

lemma mem_seg2 {α β : ℝ} (h : α ≤ β) (z : Fin 2 →₀ ℝ) :
    z ∈ segment ℝ (pt2 (0 : Fin 2) 1 α) (pt2 0 1 β) ↔ z 0 = 1 - z 1 ∧ α ≤ z 1 ∧ z 1 ≤ β := by
  rw [mem_segment_pt2 (by decide : (0 : Fin 2) ≠ 1) h]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, fun c hc0 hc1 => ?_⟩
    fin_cases c
    · exact absurd rfl hc0
    · exact absurd rfl hc1

lemma pEdge_cast {k : ℕ} {i j : Fin (k + 1)} (h : pEdge k i j) : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by
  rw [← h]; push_cast; ring

lemma qSeg_injective (k : ℕ) (hk : 0 < k) : Function.Injective (qSeg k) := by
  intro i j h
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := congrArg (fun z : Fin 2 →₀ ℝ => z 1) h
  simp only [qSeg, pt2_apply_b (by decide : (0 : Fin 2) ≠ 1)] at h1
  rw [div_left_inj' hk'.ne'] at h1
  exact Fin.ext (Nat.cast_injective h1)

lemma pEdge_nb (k : ℕ) (hk : 0 < k) (v : Fin (k + 1)) : ∃ w, pEdge k v w ∨ pEdge k w v := by
  by_cases hv : v.val < k
  · exact ⟨⟨v.val + 1, by omega⟩, Or.inl rfl⟩
  · exact ⟨⟨v.val - 1, by omega⟩, Or.inr (by show v.val - 1 + 1 = v.val; omega)⟩

lemma qSeg_seg {k : ℕ} (hk : 0 < k) {v w : Fin (k + 1)} (h : pEdge k v w) (z : Fin 2 →₀ ℝ) :
    z ∈ segment ℝ (qSeg k v) (qSeg k w) ↔
      z 0 = 1 - z 1 ∧ ((v : ℕ) : ℝ) ≤ z 1 * k ∧ z 1 * k ≤ ((v : ℕ) : ℝ) + 1 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hle : ((v : ℕ) : ℝ) / k ≤ ((w : ℕ) : ℝ) / k := by
    rw [pEdge_cast h]
    exact div_le_div_of_nonneg_right (by linarith) hk'.le
  rw [qSeg, qSeg, mem_seg2 hle, pEdge_cast h, div_le_iff₀ hk', le_div_iff₀ hk']

def Tseg (k : ℕ) (hk : 0 < k) : SimplicialComplex ℝ (Fin 2 →₀ ℝ) :=
  graphComplex (pEdge k) (qSeg k)
    (fun v w h hq => by
      have := qSeg_injective k hk hq
      rw [this] at h
      exact absurd h (by show ¬ (w.val + 1 = w.val); omega))
    (pEdge_nb k hk)
    (by
      intro v w v' w' h h' z hz hz'
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
      rw [qSeg_seg hk h] at hz
      rw [qSeg_seg hk h'] at hz'
      obtain ⟨hz0, hz1, hz2⟩ := hz
      obtain ⟨-, hz1', hz2'⟩ := hz'
      have hzeq : ∀ u : Fin (k + 1), z 1 * k = ((u : ℕ) : ℝ) → z = qSeg k u := by
        intro u hu
        have h1 : z 1 = ((u : ℕ) : ℝ) / k := by rw [eq_div_iff hk'.ne']; exact hu
        refine eq_pt2 (by decide) (by rw [hz0, h1]) h1 fun c hc0 hc1 => ?_
        fin_cases c
        · exact absurd rfl hc0
        · exact absurd rfl hc1
      rcases lt_trichotomy v.val v'.val with hlt | heq | hgt
      · right
        have h1 : ((v : ℕ) : ℝ) + 1 ≤ ((v' : ℕ) : ℝ) := by exact_mod_cast hlt
        have h2 : z 1 * k = ((w : ℕ) : ℝ) := by rw [pEdge_cast h]; linarith
        have h3 : z 1 * k = ((v' : ℕ) : ℝ) := by linarith
        exact ⟨Or.inr (hzeq w h2), Or.inl (hzeq v' h3)⟩
      · left
        have hv : v = v' := Fin.ext heq
        have hw : w = w' := Fin.ext (by rw [← h, ← h', heq])
        rw [hv, hw]
      · right
        have h1 : ((v' : ℕ) : ℝ) + 1 ≤ ((v : ℕ) : ℝ) := by exact_mod_cast hgt
        have h2 : z 1 * k = ((w' : ℕ) : ℝ) := by rw [pEdge_cast h']; linarith
        have h3 : z 1 * k = ((v : ℕ) : ℝ) := by linarith
        exact ⟨Or.inl (hzeq v h3), Or.inr (hzeq w' h2)⟩)

def S1 : Set (Fin 2 →₀ ℝ) := {z | z 0 = 1 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}

lemma Tseg_space (k : ℕ) (hk : 0 < k) : (Tseg k hk).space = S1 := by
  classical
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  ext z
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hz⟩
    obtain ⟨v, w, hvw, hsub⟩ := gFaces_hull_sub (pEdge_nb k hk) hs
    have hz' : z ∈ segment ℝ (qSeg k v) (qSeg k w) := by
      rw [← convexHull_pair]; exact convexHull_mono hsub hz
    rw [qSeg_seg hk hvw] at hz'
    obtain ⟨h0, h1, h2⟩ := hz'
    have hv0 : (0 : ℝ) ≤ ((v : ℕ) : ℝ) := Nat.cast_nonneg _
    have hwk : ((v : ℕ) : ℝ) + 1 ≤ k := by
      have : v.val + 1 ≤ k := by have := w.isLt; rw [← hvw] at this; omega
      exact_mod_cast this
    refine ⟨h0, ?_, ?_⟩
    · by_contra hneg
      push Not at hneg
      nlinarith
    · by_contra hneg
      push Not at hneg
      nlinarith
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨i, hi, hi1, hi2⟩ := find_piece k hk (z 1) h1 h2
    have hvw : pEdge k (⟨i, by omega⟩ : Fin (k + 1)) ⟨i + 1, by omega⟩ := rfl
    refine ⟨{qSeg k ⟨i, by omega⟩, qSeg k ⟨i + 1, by omega⟩},
      Or.inr ⟨_, _, hvw, Finset.coe_pair⟩, ?_⟩
    rw [Finset.coe_pair, convexHull_pair, qSeg_seg hk hvw]
    refine ⟨h0, ?_, ?_⟩
    · rw [div_le_iff₀ hk'] at hi1; exact hi1
    · rw [le_div_iff₀ hk'] at hi2; exact hi2

lemma stdSimplex1_space : (stdSimplex 1).space = S1 := by
  classical
  have hS1 : S1 = segment ℝ (pt2 (0 : Fin 2) 1 0) (pt2 0 1 1) := by
    ext z; rw [mem_seg2 zero_le_one]; rfl
  have he0 : (Finsupp.single (0 : Fin 2) (1 : ℝ)) = pt2 0 1 0 := by
    simp only [pt2, sub_zero, Finsupp.single_zero, add_zero]
  have he1 : (Finsupp.single (1 : Fin 2) (1 : ℝ)) = pt2 0 1 1 := by
    simp only [pt2, sub_self, Finsupp.single_zero, zero_add]
  ext z
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, ⟨a, -, rfl⟩, hz⟩
    rw [hS1]
    refine convexHull_min ?_ (convex_segment _ _) hz
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    fin_cases i
    · show Finsupp.single (0 : Fin 2) (1 : ℝ) ∈ _
      rw [he0]; exact left_mem_segment ℝ _ _
    · show Finsupp.single (1 : Fin 2) (1 : ℝ) ∈ _
      rw [he1]; exact right_mem_segment ℝ _ _
  · intro hz
    rw [hS1] at hz
    refine ⟨Finset.image (fun i => Finsupp.single i (1 : ℝ)) ({0, 1} : Finset (Fin 2)),
      ⟨{0, 1}, ⟨0, by simp⟩, rfl⟩, ?_⟩
    rw [Finset.image_insert, Finset.image_singleton, Finset.coe_pair, convexHull_pair, he0, he1]
    exact hz

theorem ball_of_path {N : ℕ} (K : SimplicialComplex ℝ (EN N)) (k : ℕ) (hk : 0 < k)
    (p : Fin (k + 1) → Fin N) (hp : Function.Injective p)
    (hK : K.faces = gFaces (pEdge k) (fun i => bv (p i))) :
    K.IsCombinatorialBall 1 := by
  have hKf : K.faces.Finite := hK ▸ gFaces_finite _ _
  have hLf : (stdSimplex 1).faces.Finite :=
    (Set.toFinite {a : Finset (Fin 2) | a.Nonempty}).image _
  exact plEquiv_of_graph (pEdge k) (fun i => bv (p i)) (qSeg k) K (stdSimplex 1) (Tseg k hk) hK rfl
    hKf hLf (gFaces_finite _ _) ((Tseg_space k hk).trans stdSimplex1_space.symm)
    (qSeg_injective k hk)
    (fun v w h hvw => by rw [hvw] at h; exact absurd h (by show ¬ (w.val + 1 = w.val); omega))
    (pEdge_nb k hk) (vlin p (qSeg k)) (vlin_bv p (qSeg k) hp) finsupp_dual

end TSeg

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section TCyc

lemma mem_seg3 {a b c : Fin 3} (hab : a ≠ b) (hc : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c)
    (hca : c ≠ a) (hcb : c ≠ b) {α β : ℝ} (h : α ≤ β) (z : Fin 3 →₀ ℝ) :
    z ∈ segment ℝ (pt2 a b α) (pt2 a b β) ↔ z a = 1 - z b ∧ α ≤ z b ∧ z b ≤ β ∧ z c = 0 := by
  rw [mem_segment_pt2 hab h]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4 c hca hcb⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun x hxa hxb => ?_⟩
    rcases hc x with rfl | rfl | rfl
    · exact absurd rfl hxa
    · exact absurd rfl hxb
    · exact h4

def qCyc (m : ℕ) (j : Fin (m + 2)) : Fin 3 →₀ ℝ :=
  if j.val = 0 then pt2 0 1 0 else pt2 1 2 (((j.val : ℝ) - 1) / m)

def cEdge (m : ℕ) (a b : Fin (m + 2)) : Prop := a.val + 1 = b.val ∨ (a.val = m + 1 ∧ b.val = 0)

lemma pt2_01_1 : pt2 (0 : Fin 3) 1 1 = pt2 1 2 0 := by
  simp only [pt2, sub_self, Finsupp.single_zero, zero_add, sub_zero, add_zero]

lemma pt2_12_1 : pt2 (1 : Fin 3) 2 1 = pt2 2 0 0 := by
  simp only [pt2, sub_self, Finsupp.single_zero, zero_add, sub_zero, add_zero]

lemma pt2_20_1 : pt2 (2 : Fin 3) 0 1 = pt2 0 1 0 := by
  simp only [pt2, sub_self, Finsupp.single_zero, zero_add, sub_zero, add_zero]

def segL (z : Fin 3 →₀ ℝ) : Prop := z 0 = 1 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ z 2 = 0

def segM (m : ℕ) (a : ℕ) (z : Fin 3 →₀ ℝ) : Prop :=
  z 1 = 1 - z 2 ∧ (a : ℝ) - 1 ≤ z 2 * m ∧ z 2 * m ≤ a ∧ z 0 = 0

def segR (z : Fin 3 →₀ ℝ) : Prop := z 2 = 1 - z 0 ∧ 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0

lemma qCyc_seg {m : ℕ} (hm : 0 < m) {a b : Fin (m + 2)} (h : cEdge m a b) (z : Fin 3 →₀ ℝ) :
    z ∈ segment ℝ (qCyc m a) (qCyc m b) ↔
      (a.val = 0 ∧ segL z) ∨ (1 ≤ a.val ∧ a.val ≤ m ∧ segM m a.val z) ∨ (a.val = m + 1 ∧ segR z) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h with h | ⟨h1, h2⟩
  · by_cases ha : a.val = 0
    · have hb : b.val = 1 := by omega
      have hqa : qCyc m a = pt2 0 1 0 := by rw [qCyc, if_pos ha]
      have hqb : qCyc m b = pt2 0 1 1 := by
        rw [qCyc, if_neg (by omega), hb, pt2_01_1]; simp
      rw [hqa, hqb, mem_seg3 (a := 0) (b := 1) (c := 2) (by decide) h3 (by decide) (by decide)
        zero_le_one]
      constructor
      · intro hz; exact Or.inl ⟨ha, hz⟩
      · rintro (⟨-, hz⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
        · exact hz
        · omega
        · omega
    · have hqa : qCyc m a = pt2 1 2 (((a.val : ℝ) - 1) / m) := by rw [qCyc, if_neg ha]
      have hqb : qCyc m b = pt2 1 2 ((a.val : ℝ) / m) := by
        rw [qCyc, if_neg (by omega), ← h]; push_cast; ring_nf
      have hle : ((a.val : ℝ) - 1) / m ≤ (a.val : ℝ) / m :=
        div_le_div_of_nonneg_right (by linarith) hm'.le
      have hbm : a.val ≤ m := by have := b.isLt; omega
      rw [hqa, hqb, mem_seg3 (a := 1) (b := 2) (c := 0) (by decide)
        (fun x => by have := h3 x; tauto) (by decide) (by decide) hle, div_le_iff₀ hm',
        le_div_iff₀ hm']
      constructor
      · intro hz; exact Or.inr (Or.inl ⟨by omega, hbm, hz⟩)
      · rintro (⟨h1, -⟩ | ⟨-, -, hz⟩ | ⟨h1, -⟩)
        · omega
        · exact hz
        · omega
  · have hqa : qCyc m a = pt2 2 0 0 := by
      rw [qCyc, if_neg (by omega), h1, ← pt2_12_1]
      congr 1
      push_cast
      field_simp
      ring
    have hqb : qCyc m b = pt2 2 0 1 := by rw [qCyc, if_pos h2, pt2_20_1]
    rw [hqa, hqb, mem_seg3 (a := 2) (b := 0) (c := 1) (by decide)
      (fun x => by have := h3 x; tauto) (by decide) (by decide) zero_le_one]
    constructor
    · intro hz; exact Or.inr (Or.inr ⟨h1, hz⟩)
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, hz⟩)
      · omega
      · omega
      · exact hz

lemma eq_qCyc_zero {m : ℕ} {z : Fin 3 →₀ ℝ} (u : Fin (m + 2)) (hu : u.val = 0) (h0 : z 0 = 1)
    (h1 : z 1 = 0) (h2 : z 2 = 0) : z = qCyc m u := by
  rw [qCyc, if_pos hu]
  refine eq_pt2 (by decide) (by rw [h0, sub_zero]) h1 fun c hc0 hc1 => ?_
  fin_cases c
  · exact absurd rfl hc0
  · exact absurd rfl hc1
  · exact h2

lemma eq_qCyc_pos {m : ℕ} (hm : 0 < m) {z : Fin 3 →₀ ℝ} (u : Fin (m + 2)) (hu : 1 ≤ u.val)
    (h0 : z 0 = 0) (h1 : z 1 = 1 - z 2) (h2 : z 2 * m = (u.val : ℝ) - 1) : z = qCyc m u := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [qCyc, if_neg (by omega)]
  have h3 : z 2 = ((u.val : ℝ) - 1) / m := by rw [eq_div_iff hm'.ne']; exact h2
  refine eq_pt2 (by decide) (by rw [h1, h3]) h3 fun c hc1 hc2 => ?_
  fin_cases c
  · exact h0
  · exact absurd rfl hc1
  · exact absurd rfl hc2

lemma qCyc_injective (m : ℕ) (hm : 0 < m) : Function.Injective (qCyc m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  intro i j h
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · have h0 := congrArg (fun z : Fin 3 →₀ ℝ => z 0) h
    simp only [qCyc, if_pos hi, if_neg hj, pt2_apply_a (by decide : (0 : Fin 3) ≠ 1),
      pt2_apply_c (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)] at h0
    norm_num at h0
  · have h0 := congrArg (fun z : Fin 3 →₀ ℝ => z 0) h
    simp only [qCyc, if_pos hj, if_neg hi, pt2_apply_a (by decide : (0 : Fin 3) ≠ 1),
      pt2_apply_c (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)] at h0
    norm_num at h0
  · have h2 := congrArg (fun z : Fin 3 →₀ ℝ => z 2) h
    simp only [qCyc, if_neg hi, if_neg hj, pt2_apply_b (by decide : (1 : Fin 3) ≠ 2)] at h2
    rw [div_left_inj' hm'.ne'] at h2
    have h3 : (i.val : ℝ) = j.val := by linarith
    exact Fin.ext (Nat.cast_injective h3)

lemma cEdge_nb (m : ℕ) (v : Fin (m + 2)) : ∃ w, cEdge m v w ∨ cEdge m w v := by
  by_cases hv : v.val < m + 1
  · exact ⟨⟨v.val + 1, by omega⟩, Or.inl (Or.inl rfl)⟩
  · exact ⟨⟨0, by omega⟩, Or.inl (Or.inr ⟨by have := v.isLt; omega, rfl⟩)⟩

lemma cEdge_ne (m : ℕ) (v w : Fin (m + 2)) (h : cEdge m v w) : v ≠ w := by
  rintro rfl
  rcases h with h | ⟨h1, h2⟩ <;> omega

def Tcyc (m : ℕ) (hm : 0 < m) : SimplicialComplex ℝ (Fin 3 →₀ ℝ) :=
  graphComplex (cEdge m) (qCyc m)
    (fun v w h hq => cEdge_ne m v w h (qCyc_injective m hm hq))
    (cEdge_nb m)
    (by
      intro v w v' w' h h' z hz hz'
      have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
      rw [qCyc_seg hm h] at hz
      rw [qCyc_seg hm h'] at hz'
      have hwv : w.val = v.val + 1 ∨ (v.val = m + 1 ∧ w.val = 0) := by
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      have hwv' : w'.val = v'.val + 1 ∨ (v'.val = m + 1 ∧ w'.val = 0) := by
        rcases h' with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr h'
      rcases hz with ⟨hv, hL⟩ | ⟨hv1, hv2, hM⟩ | ⟨hv, hR⟩ <;>
        rcases hz' with ⟨hv', hL'⟩ | ⟨hv1', hv2', hM'⟩ | ⟨hv', hR'⟩
      ·
        left
        have e1 : v = v' := Fin.ext (by omega)
        have e2 : w = w' := Fin.ext (by omega)
        rw [e1, e2]
      ·
        right
        obtain ⟨a0, a1, a2, a3⟩ := hL
        obtain ⟨b0, b1, b2, b3⟩ := hM'
        rw [a3, zero_mul] at b1 b2
        have hv'1 : v'.val = 1 := by
          have : ((v'.val : ℕ) : ℝ) ≤ 1 := by linarith
          have : v'.val ≤ 1 := by exact_mod_cast this
          omega
        have hz1 : z 1 = 1 - z 2 := b0
        have key : ∀ u : Fin (m + 2), u.val = 1 → z = qCyc m u := fun u hu =>
          eq_qCyc_pos hm u (by omega) b3 hz1 (by rw [a3, zero_mul, hu]; norm_num)
        exact ⟨Or.inr (key w (by omega)), Or.inl (key v' hv'1)⟩
      ·
        right
        obtain ⟨a0, a1, a2, a3⟩ := hL
        obtain ⟨b0, b1, b2, b3⟩ := hR'
        have key : ∀ u : Fin (m + 2), u.val = 0 → z = qCyc m u := fun u hu =>
          eq_qCyc_zero u hu (by rw [a0, b3, sub_zero]) b3 a3
        exact ⟨Or.inl (key v hv), Or.inr (key w' (by omega))⟩
      ·
        right
        obtain ⟨a0, a1, a2, a3⟩ := hL'
        obtain ⟨b0, b1, b2, b3⟩ := hM
        rw [a3, zero_mul] at b1 b2
        have hv1' : v.val = 1 := by
          have : ((v.val : ℕ) : ℝ) ≤ 1 := by linarith
          have : v.val ≤ 1 := by exact_mod_cast this
          omega
        have key : ∀ u : Fin (m + 2), u.val = 1 → z = qCyc m u := fun u hu =>
          eq_qCyc_pos hm u (by omega) b3 b0 (by rw [a3, zero_mul, hu]; norm_num)
        exact ⟨Or.inl (key v hv1'), Or.inr (key w' (by omega))⟩
      ·
        obtain ⟨a0, a1, a2, a3⟩ := hM
        obtain ⟨b0, b1, b2, b3⟩ := hM'
        have key : ∀ u : Fin (m + 2), 1 ≤ u.val → z 2 * m = (u.val : ℝ) - 1 → z = qCyc m u :=
          fun u hu h2 => eq_qCyc_pos hm u hu a3 a0 h2
        rcases lt_trichotomy v.val v'.val with hlt | heq | hgt
        · right
          have h1 : ((v.val : ℕ) : ℝ) + 1 ≤ ((v'.val : ℕ) : ℝ) := by exact_mod_cast hlt
          have hw : ((w.val : ℕ) : ℝ) = (v.val : ℝ) + 1 := by
            have : w.val = v.val + 1 := by omega
            rw [this]; push_cast; ring
          exact ⟨Or.inr (key w (by omega) (by rw [hw]; linarith)),
            Or.inl (key v' hv1' (by linarith))⟩
        · left
          have e1 : v = v' := Fin.ext heq
          have e2 : w = w' := Fin.ext (by omega)
          rw [e1, e2]
        · right
          have h1 : ((v'.val : ℕ) : ℝ) + 1 ≤ ((v.val : ℕ) : ℝ) := by exact_mod_cast hgt
          have hw : ((w'.val : ℕ) : ℝ) = (v'.val : ℝ) + 1 := by
            have : w'.val = v'.val + 1 := by omega
            rw [this]; push_cast; ring
          exact ⟨Or.inl (key v hv1 (by linarith)),
            Or.inr (key w' (by omega) (by rw [hw]; linarith))⟩
      ·
        right
        obtain ⟨a0, a1, a2, a3⟩ := hM
        obtain ⟨b0, b1, b2, b3⟩ := hR'
        have hz2 : z 2 = 1 := by rw [b0, a3, sub_zero]
        rw [hz2, one_mul] at a1 a2
        have hvm : v.val = m := by
          have : (m : ℝ) ≤ ((v.val : ℕ) : ℝ) := a2
          have : m ≤ v.val := by exact_mod_cast this
          omega
        have key : ∀ u : Fin (m + 2), u.val = m + 1 → z = qCyc m u := fun u hu =>
          eq_qCyc_pos hm u (by omega) a3 a0 (by rw [hz2, one_mul, hu]; push_cast; ring)
        exact ⟨Or.inr (key w (by omega)), Or.inl (key v' hv')⟩
      ·
        right
        obtain ⟨a0, a1, a2, a3⟩ := hL'
        obtain ⟨b0, b1, b2, b3⟩ := hR
        have key : ∀ u : Fin (m + 2), u.val = 0 → z = qCyc m u := fun u hu =>
          eq_qCyc_zero u hu (by rw [a0, b3, sub_zero]) b3 a3
        exact ⟨Or.inr (key w (by omega)), Or.inl (key v' hv')⟩
      ·
        right
        obtain ⟨a0, a1, a2, a3⟩ := hM'
        obtain ⟨b0, b1, b2, b3⟩ := hR
        have hz2 : z 2 = 1 := by rw [b0, a3, sub_zero]
        rw [hz2, one_mul] at a1 a2
        have hvm : v'.val = m := by
          have : (m : ℝ) ≤ ((v'.val : ℕ) : ℝ) := a2
          have : m ≤ v'.val := by exact_mod_cast this
          omega
        have key : ∀ u : Fin (m + 2), u.val = m + 1 → z = qCyc m u := fun u hu =>
          eq_qCyc_pos hm u (by omega) a3 a0 (by rw [hz2, one_mul, hu]; push_cast; ring)
        exact ⟨Or.inl (key v hv), Or.inr (key w' (by omega))⟩
      ·
        left
        have e1 : v = v' := Fin.ext (by omega)
        have e2 : w = w' := Fin.ext (by omega)
        rw [e1, e2])

def B2 : Set (Fin 3 →₀ ℝ) :=
  {z | (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2) ∧ z 0 + z 1 + z 2 = 1 ∧ (z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0)}

lemma Tcyc_space (m : ℕ) (hm : 0 < m) : (Tcyc m hm).space = B2 := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  ext z
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hz⟩
    obtain ⟨v, w, hvw, hsub⟩ := gFaces_hull_sub (cEdge_nb m) hs
    have hz' : z ∈ segment ℝ (qCyc m v) (qCyc m w) := by
      rw [← convexHull_pair]; exact convexHull_mono hsub hz
    rw [qCyc_seg hm hvw] at hz'
    rcases hz' with ⟨-, a0, a1, a2, a3⟩ | ⟨hv1, hv2, a0, a1, a2, a3⟩ | ⟨-, a0, a1, a2, a3⟩
    · exact ⟨⟨by linarith, a1, by linarith⟩, by linarith, Or.inr (Or.inr a3)⟩
    · have h1 : (1 : ℝ) ≤ ((v.val : ℕ) : ℝ) := by exact_mod_cast hv1
      have h2 : ((v.val : ℕ) : ℝ) ≤ m := by exact_mod_cast hv2
      have h3 : 0 ≤ z 2 := by
        by_contra hneg
        push Not at hneg
        nlinarith
      have h4 : z 2 ≤ 1 := by
        by_contra hneg
        push Not at hneg
        nlinarith
      exact ⟨⟨by linarith, by linarith, h3⟩, by linarith, Or.inl a3⟩
    · exact ⟨⟨a1, by linarith, by linarith⟩, by linarith, Or.inr (Or.inl a3)⟩
  · rintro ⟨⟨h0, h1, h2⟩, hsum, hzero⟩
    have hface : ∀ v w : Fin (m + 2), cEdge m v w → z ∈ segment ℝ (qCyc m v) (qCyc m w) →
        ∃ s ∈ (Tcyc m hm).faces, z ∈ convexHull ℝ (s : Set (Fin 3 →₀ ℝ)) := by
      intro v w h hz
      refine ⟨{qCyc m v, qCyc m w}, Or.inr ⟨v, w, h, Finset.coe_pair⟩, ?_⟩
      rw [Finset.coe_pair, convexHull_pair]
      exact hz
    rcases hzero with hz0 | hz1 | hz2
    · obtain ⟨i, hi, hi1, hi2⟩ := find_piece m hm (z 2) h2 (by linarith)
      have hvw : cEdge m (⟨i + 1, by omega⟩ : Fin (m + 2)) ⟨i + 2, by omega⟩ := Or.inl rfl
      refine hface _ _ hvw ?_
      rw [qCyc_seg hm hvw]
      refine Or.inr (Or.inl ⟨by show 1 ≤ i + 1; omega, by show i + 1 ≤ m; omega, ?_⟩)
      rw [div_le_iff₀ hm'] at hi1
      rw [le_div_iff₀ hm'] at hi2
      refine ⟨by linarith, ?_, ?_, hz0⟩
      · show (((i + 1 : ℕ) : ℝ)) - 1 ≤ z 2 * m
        push_cast; linarith
      · show z 2 * m ≤ ((i + 1 : ℕ) : ℝ)
        push_cast; linarith
    · have hvw : cEdge m (⟨m + 1, by omega⟩ : Fin (m + 2)) ⟨0, by omega⟩ := Or.inr ⟨rfl, rfl⟩
      refine hface _ _ hvw ?_
      rw [qCyc_seg hm hvw]
      exact Or.inr (Or.inr ⟨rfl, by linarith, h0, by linarith, hz1⟩)
    · have hvw : cEdge m (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ := Or.inl rfl
      refine hface _ _ hvw ?_
      rw [qCyc_seg hm hvw]
      exact Or.inl ⟨rfl, by linarith, h1, by linarith, hz2⟩

lemma single_eq_pt2 :
    (Finsupp.single (0 : Fin 3) (1 : ℝ) = pt2 0 1 0 ∧ Finsupp.single (1 : Fin 3) (1 : ℝ) = pt2 0 1 1) ∧
    (Finsupp.single (1 : Fin 3) (1 : ℝ) = pt2 1 2 0 ∧ Finsupp.single (2 : Fin 3) (1 : ℝ) = pt2 1 2 1) ∧
    (Finsupp.single (2 : Fin 3) (1 : ℝ) = pt2 2 0 0 ∧ Finsupp.single (0 : Fin 3) (1 : ℝ) = pt2 2 0 1) := by
  simp only [pt2, sub_self, sub_zero, Finsupp.single_zero, add_zero, zero_add, and_self]

lemma stdSimplexBoundary2_space : (stdSimplexBoundary 2).space = B2 := by
  classical
  obtain ⟨⟨e01a, e01b⟩, ⟨e12a, e12b⟩, ⟨e20a, e20b⟩⟩ := single_eq_pt2
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hL : ∀ z : Fin 3 →₀ ℝ, z ∈ segment ℝ (pt2 (0 : Fin 3) 1 0) (pt2 0 1 1) ↔
      z 0 = 1 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ z 2 = 0 := fun z =>
    mem_seg3 (a := 0) (b := 1) (c := 2) (by decide) h3 (by decide) (by decide) zero_le_one z
  have hM : ∀ z : Fin 3 →₀ ℝ, z ∈ segment ℝ (pt2 (1 : Fin 3) 2 0) (pt2 1 2 1) ↔
      z 1 = 1 - z 2 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 ∧ z 0 = 0 := fun z =>
    mem_seg3 (a := 1) (b := 2) (c := 0) (by decide) (fun x => by have := h3 x; tauto) (by decide)
      (by decide) zero_le_one z
  have hR : ∀ z : Fin 3 →₀ ℝ, z ∈ segment ℝ (pt2 (2 : Fin 3) 0 0) (pt2 2 0 1) ↔
      z 2 = 1 - z 0 ∧ 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0 := fun z =>
    mem_seg3 (a := 2) (b := 0) (c := 1) (by decide) (fun x => by have := h3 x; tauto) (by decide)
      (by decide) zero_le_one z
  ext z
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, ⟨a, ⟨-, hau⟩, rfl⟩, hz⟩
    obtain ⟨c, hc⟩ : ∃ c, c ∉ a := by
      by_contra hcon
      push Not at hcon
      exact hau (Finset.eq_univ_iff_forall.2 hcon)
    have hgen : ∀ (p q : Fin 3 →₀ ℝ), (∀ i ∈ a, Finsupp.single i (1 : ℝ) = p ∨
        Finsupp.single i (1 : ℝ) = q) → z ∈ segment ℝ p q := by
      intro p q hpq
      refine convexHull_min ?_ (convex_segment p q) hz
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rcases hpq i hi with h | h
      · rw [h]; exact left_mem_segment ℝ _ _
      · rw [h]; exact right_mem_segment ℝ _ _
    fin_cases c
    · have := (hM z).1 (hgen _ _ fun i hi => by
        fin_cases i
        · exact absurd hi hc
        · exact Or.inl e12a
        · exact Or.inr e12b)
      obtain ⟨a0, a1, a2, a3⟩ := this
      exact ⟨⟨by linarith, by linarith, a1⟩, by linarith, Or.inl a3⟩
    · have := (hR z).1 (hgen _ _ fun i hi => by
        fin_cases i
        · exact Or.inr e20b
        · exact absurd hi hc
        · exact Or.inl e20a)
      obtain ⟨a0, a1, a2, a3⟩ := this
      exact ⟨⟨a1, by linarith, by linarith⟩, by linarith, Or.inr (Or.inl a3)⟩
    · have := (hL z).1 (hgen _ _ fun i hi => by
        fin_cases i
        · exact Or.inl e01a
        · exact Or.inr e01b
        · exact absurd hi hc)
      obtain ⟨a0, a1, a2, a3⟩ := this
      exact ⟨⟨by linarith, a1, by linarith⟩, by linarith, Or.inr (Or.inr a3)⟩
  · rintro ⟨⟨h0, h1, h2⟩, hsum, hzero⟩
    have hface : ∀ i j : Fin 3, ({i, j} : Finset (Fin 3)) ≠ Finset.univ →
        z ∈ segment ℝ (Finsupp.single i (1 : ℝ)) (Finsupp.single j (1 : ℝ)) →
        ∃ s ∈ (stdSimplexBoundary 2).faces, z ∈ convexHull ℝ (s : Set (Fin 3 →₀ ℝ)) := by
      intro i j hij hz
      refine ⟨Finset.image (fun i => Finsupp.single i (1 : ℝ)) ({i, j} : Finset (Fin 3)),
        ⟨{i, j}, ⟨⟨i, by simp⟩, hij⟩, rfl⟩, ?_⟩
      rw [Finset.image_insert, Finset.image_singleton, Finset.coe_pair, convexHull_pair]
      exact hz
    rcases hzero with hz0 | hz1 | hz2
    · refine hface 1 2 (by decide) ?_
      rw [e12a, e12b, hM]
      exact ⟨by linarith, h2, by linarith, hz0⟩
    · refine hface 2 0 (by decide) ?_
      rw [e20a, e20b, hR]
      exact ⟨by linarith, h0, by linarith, hz1⟩
    · refine hface 0 1 (by decide) ?_
      rw [e01a, e01b, hL]
      exact ⟨by linarith, h1, by linarith, hz2⟩

theorem sphere_of_cycle {N : ℕ} (K : SimplicialComplex ℝ (EN N)) (m : ℕ) (hm : 0 < m)
    (p : Fin (m + 2) → Fin N) (hp : Function.Injective p)
    (hK : K.faces = gFaces (cEdge m) (fun i => bv (p i))) :
    K.IsCombinatorialSphere 1 := by
  have hKf : K.faces.Finite := hK ▸ gFaces_finite _ _
  have hLf : (stdSimplexBoundary 2).faces.Finite :=
    (Set.toFinite {a : Finset (Fin 3) | a.Nonempty ∧ a ≠ Finset.univ}).image _
  exact plEquiv_of_graph (cEdge m) (fun i => bv (p i)) (qCyc m) K (stdSimplexBoundary 2)
    (Tcyc m hm) hK rfl hKf hLf (gFaces_finite _ _)
    ((Tcyc_space m hm).trans stdSimplexBoundary2_space.symm) (qCyc_injective m hm)
    (cEdge_ne m) (cEdge_nb m) (vlin p (qCyc m)) (vlin_bv p (qCyc m) hp) finsupp_dual

end TCyc

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

def tv {N : ℕ} (t : Fin N × Fin N × Fin N) : Fin 3 → Fin N := ![t.1, t.2.1, t.2.2]

def inTri {N : ℕ} (v : Fin N) (t : Fin N × Fin N × Fin N) : Prop := v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

instance {N : ℕ} (v : Fin N) (t : Fin N × Fin N × Fin N) : Decidable (inTri v t) := by
  unfold inTri; infer_instance

lemma inTri_iff {N : ℕ} (v : Fin N) (t : Fin N × Fin N × Fin N) : inTri v t ↔ v ∈ triSet t := by
  simp only [inTri, triSet, Finset.mem_insert, Finset.mem_singleton]

lemma inTri_tv {N : ℕ} (t : Fin N × Fin N × Fin N) (r : Fin 3) : inTri (tv t r) t := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def triGood {N : ℕ} (t : Fin N × Fin N × Fin N) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

instance {N : ℕ} (t : Fin N × Fin N × Fin N) : Decidable (triGood t) := by
  unfold triGood; infer_instance

lemma triSet_card {N : ℕ} {t : Fin N × Fin N × Fin N} (h : triGood t) : (triSet t).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [triSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h3
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩

lemma tv_injective {N : ℕ} {t : Fin N × Fin N × Fin N} (h : triGood t) :
    Function.Injective (tv t) := by
  obtain ⟨h1, h2, h3⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [tv] at hij; tauto)

def triHas {N : ℕ} (t : Fin N × Fin N × Fin N) (a b c : Fin N) : Prop :=
  inTri a t ∧ inTri b t ∧ inTri c t

instance {N : ℕ} (t : Fin N × Fin N × Fin N) (a b c : Fin N) : Decidable (triHas t a b c) := by
  unfold triHas; infer_instance

lemma triSet_eq_of_triHas {N : ℕ} {t : Fin N × Fin N × Fin N} (ht : triGood t) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : triHas t a b c) : triSet t = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (inTri_iff _ _).1 h.1
    · exact (inTri_iff _ _).1 h.2.1
    · exact (inTri_iff _ _).1 h.2.2
  · rw [triSet_card ht, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩

structure LinkAt {N : ℕ} (T : List (Fin N × Fin N × Fin N)) (v : Fin N) {n : ℕ}
    (E : Fin n → Fin n → Prop) (p : Fin n → Fin N) : Prop where
  inj : Function.Injective p
  notMem : ∀ i, p i ≠ v
  ne : ∀ i j, E i j → i ≠ j
  nb : ∀ i, ∃ j, E i j ∨ E j i
  sub : ∀ t ∈ T, inTri v t → ∃ i j, E i j ∧ triSet t = {v, p i, p j}
  sup : ∀ i j, E i j → ∃ t ∈ T, triSet t = {v, p i, p j}

lemma link_faces_eq {N : ℕ} [DecidableEq (EN N)] {T : List (Fin N × Fin N × Fin N)} {v : Fin N}
    {n : ℕ} {E : Fin n → Fin n → Prop} {p : Fin n → Fin N} (h : LinkAt T v E p) :
    ((cplx T).link {bv v}).faces = gFaces E (fun i => bv (p i)) := by
  ext s
  rw [mem_link_faces]
  constructor
  · rintro ⟨a, hane, hva, ⟨t, ht, hins⟩, rfl⟩
    have hvt : inTri v t := (inTri_iff v t).2 (hins (Finset.mem_insert_self v a))
    obtain ⟨i, j, hij, hset⟩ := h.sub t ht hvt
    have hsub : a ⊆ {p i, p j} := by
      intro x hx
      have hx' := hins (Finset.mem_insert_of_mem hx)
      rw [hset] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | hx'
      · exact absurd hx hva
      · exact hx'
    have hsub' : (a : Set (Fin N)) ⊆ {p i, p j} := by
      intro x hx
      have h5 := hsub (Finset.mem_coe.1 hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5
      exact h5
    rw [Set.subset_pair_iff_eq] at hsub'
    rcases hsub' with h0 | h1 | h2 | h3
    · exact absurd (Finset.coe_eq_empty.1 h0) hane.ne_empty
    · left
      refine ⟨i, ?_⟩
      rw [Finset.coe_map, h1, Set.image_singleton]
      rfl
    · left
      refine ⟨j, ?_⟩
      rw [Finset.coe_map, h2, Set.image_singleton]
      rfl
    · right
      refine ⟨i, j, hij, ?_⟩
      rw [Finset.coe_map, h3, Set.image_pair]
      rfl
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hs⟩)
    · obtain ⟨j, hj⟩ := h.nb i
      have htri : ∃ t ∈ T, insert v {p i} ⊆ triSet t := by
        rcases hj with hj | hj
        · obtain ⟨t, ht, hset⟩ := h.sup i j hj
          refine ⟨t, ht, ?_⟩
          rw [hset]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        · obtain ⟨t, ht, hset⟩ := h.sup j i hj
          refine ⟨t, ht, ?_⟩
          rw [hset]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
      refine ⟨{p i}, Finset.singleton_nonempty _, ?_, htri, ?_⟩
      · rw [Finset.mem_singleton]; exact (h.notMem i).symm
      · apply Finset.coe_injective
        rw [hi, Finset.map_singleton, Finset.coe_singleton]
        rfl
    · obtain ⟨t, ht, hset⟩ := h.sup i j hij
      refine ⟨{p i, p j}, Finset.insert_nonempty _ _, ?_, ⟨t, ht, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(h.notMem i).symm, (h.notMem j).symm⟩
      · rw [hset]
      · apply Finset.coe_injective
        rw [hs, Finset.coe_map, Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
        rfl

def linkOpen {N : ℕ} (T : List (Fin N × Fin N × Fin N)) (v : Fin N) (L : List (Fin N)) : Prop :=
  L.Nodup ∧ v ∉ L ∧ 2 ≤ L.length ∧
  (∀ t ∈ T, inTri v t → ∃ i, i < L.length - 1 ∧ triHas t v (L.getD i v) (L.getD (i + 1) v)) ∧
  (∀ i, i < L.length - 1 → ∃ t ∈ T, triHas t v (L.getD i v) (L.getD (i + 1) v))

instance {N : ℕ} (T : List (Fin N × Fin N × Fin N)) (v : Fin N) (L : List (Fin N)) :
    Decidable (linkOpen T v L) := by
  unfold linkOpen; infer_instance

def linkClosed {N : ℕ} (T : List (Fin N × Fin N × Fin N)) (v : Fin N) (L : List (Fin N)) : Prop :=
  L.Nodup ∧ v ∉ L ∧ 3 ≤ L.length ∧
  (∀ t ∈ T, inTri v t →
    ∃ i, i < L.length ∧ triHas t v (L.getD i v) (L.getD ((i + 1) % L.length) v)) ∧
  (∀ i, i < L.length → ∃ t ∈ T, triHas t v (L.getD i v) (L.getD ((i + 1) % L.length) v))

instance {N : ℕ} (T : List (Fin N × Fin N × Fin N)) (v : Fin N) (L : List (Fin N)) :
    Decidable (linkClosed T v L) := by
  unfold linkClosed; infer_instance

lemma getD_inj {N : ℕ} {L : List (Fin N)} (hL : L.Nodup) (v : Fin N) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (h : L.getD i v = L.getD j v) : i = j := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff hL).1 h

lemma getD_ne {N : ℕ} {L : List (Fin N)} (v : Fin N) (hv : v ∉ L) {i : ℕ} (hi : i < L.length) :
    L.getD i v ≠ v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  intro h
  exact hv (h ▸ List.getElem_mem hi)

lemma linkAt_of_open {N : ℕ} {T : List (Fin N × Fin N × Fin N)} (hgood : ∀ t ∈ T, triGood t)
    {v : Fin N} {L : List (Fin N)} (h : linkOpen T v L) :
    LinkAt T v (pEdge (L.length - 1)) (fun i : Fin (L.length - 1 + 1) => L.getD i.val v) := by
  obtain ⟨hnd, hv, hlen, hsub, hsup⟩ := h
  have hlt : ∀ i : Fin (L.length - 1 + 1), i.val < L.length := fun i => by have := i.isLt; omega
  refine ⟨fun i j hij => Fin.ext (getD_inj hnd v (hlt i) (hlt j) hij),
    fun i => getD_ne v hv (hlt i), fun i j hij he => ?_, pEdge_nb _ (by omega), ?_, ?_⟩
  · rw [he] at hij
    exact absurd hij (by show ¬ (j.val + 1 = j.val); omega)
  · intro t ht hvt
    obtain ⟨i, hi, htri⟩ := hsub t ht hvt
    refine ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, rfl, ?_⟩
    show triSet t = {v, L.getD i v, L.getD (i + 1) v}
    exact triSet_eq_of_triHas (hgood t ht) (getD_ne v hv (by omega)).symm
      (getD_ne v hv (by omega)).symm
      (fun he => by have := getD_inj hnd v (by omega) (by omega) he; omega) htri
  · intro i j hij
    have hij' : i.val + 1 = j.val := hij
    obtain ⟨t, ht, htri⟩ := hsup i.val (by have := hlt j; omega)
    refine ⟨t, ht, ?_⟩
    have := triSet_eq_of_triHas (hgood t ht) (getD_ne v hv (hlt i)).symm
      (getD_ne v hv (by have := hlt j; omega)).symm
      (fun he => by have := getD_inj hnd v (hlt i) (by have := hlt j; omega) he; omega) htri
    rw [this, hij']

lemma linkAt_of_closed {N : ℕ} {T : List (Fin N × Fin N × Fin N)} (hgood : ∀ t ∈ T, triGood t)
    {v : Fin N} {L : List (Fin N)} (h : linkClosed T v L) :
    LinkAt T v (cEdge (L.length - 2)) (fun i : Fin (L.length - 2 + 2) => L.getD i.val v) := by
  obtain ⟨hnd, hv, hlen, hsub, hsup⟩ := h
  have hlt : ∀ i : Fin (L.length - 2 + 2), i.val < L.length := fun i => by have := i.isLt; omega
  have hmod : ∀ i : ℕ, i < L.length → (i + 1) % L.length < L.length :=
    fun i _ => Nat.mod_lt _ (by omega)
  have hnext : ∀ i : ℕ, i < L.length → (i + 1) % L.length ≠ i := by
    intro i hi he
    by_cases h1 : i + 1 < L.length
    · rw [Nat.mod_eq_of_lt h1] at he; omega
    · have : i + 1 = L.length := by omega
      rw [this, Nat.mod_self] at he; omega
  have hedge : ∀ a b : Fin (L.length - 2 + 2), cEdge (L.length - 2) a b ↔
      b.val = (a.val + 1) % L.length := by
    intro a b
    have ha := hlt a
    have hb := hlt b
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · rw [Nat.mod_eq_of_lt (by omega)]; exact h1.symm
      · have : a.val + 1 = L.length := by omega
        rw [this, Nat.mod_self]; exact h2
    · intro hb'
      by_cases h1 : a.val + 1 < L.length
      · rw [Nat.mod_eq_of_lt h1] at hb'; exact Or.inl hb'.symm
      · have : a.val + 1 = L.length := by omega
        rw [this, Nat.mod_self] at hb'
        exact Or.inr ⟨by omega, hb'⟩
  refine ⟨fun i j hij => Fin.ext (getD_inj hnd v (hlt i) (hlt j) hij),
    fun i => getD_ne v hv (hlt i), cEdge_ne _, cEdge_nb _, ?_, ?_⟩
  · intro t ht hvt
    obtain ⟨i, hi, htri⟩ := hsub t ht hvt
    refine ⟨⟨i, by omega⟩, ⟨(i + 1) % L.length, by have := hmod i hi; omega⟩,
      (hedge _ _).2 rfl, ?_⟩
    show triSet t = {v, L.getD i v, L.getD ((i + 1) % L.length) v}
    exact triSet_eq_of_triHas (hgood t ht) (getD_ne v hv hi).symm
      (getD_ne v hv (hmod i hi)).symm
      (fun he => hnext i hi (getD_inj hnd v hi (hmod i hi) he).symm) htri
  · intro i j hij
    have hj : j.val = (i.val + 1) % L.length := (hedge i j).1 hij
    obtain ⟨t, ht, htri⟩ := hsup i.val (hlt i)
    refine ⟨t, ht, ?_⟩
    have := triSet_eq_of_triHas (hgood t ht) (getD_ne v hv (hlt i)).symm
      (getD_ne v hv (hmod i.val (hlt i))).symm
      (fun he => hnext i.val (hlt i) (getD_inj hnd v (hlt i) (hmod i.val (hlt i)) he).symm) htri
    rw [this, hj]

theorem cplx_isManifold {N : ℕ} [DecidableEq (EN N)] (T : List (Fin N × Fin N × Fin N))
    (lk : Fin N → Bool × List (Fin N)) (hgood : ∀ t ∈ T, triGood t)
    (hlk : ∀ v, (∃ t ∈ T, inTri v t) →
      if (lk v).1 then linkClosed T v (lk v).2 else linkOpen T v (lk v).2) :
    (cplx T).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨cplx_faces_finite T, fun x hx => ?_⟩
  obtain ⟨v, ⟨t, ht, hvt⟩, rfl⟩ := mem_cplx_vertices.1 hx
  have h := hlk v ⟨t, ht, (inTri_iff v t).2 hvt⟩
  show ((cplx T).link {bv v}).IsCombinatorialSphere 1 ∨ ((cplx T).link {bv v}).IsCombinatorialBall 1
  by_cases hcl : (lk v).1 = true
  · rw [if_pos hcl] at h
    left
    have hL := linkAt_of_closed hgood h
    exact sphere_of_cycle _ _ (by have := h.2.2.1; omega) _ hL.inj (link_faces_eq hL)
  · rw [if_neg hcl] at h
    right
    have hL := linkAt_of_open hgood h
    exact ball_of_path _ _ (by have := h.2.2.1; omega) _ hL.inj (link_faces_eq hL)

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Orient

variable {N : ℕ}

open Classical in
def oFun (T : List (Fin N × Fin N × Fin N)) (f : Fin 3 → EN N) : ℤ :=
  ∑ t ∈ T.toFinset, ∑ σ : Equiv.Perm (Fin 3),
    if f = (fun i => bv (tv t (σ i))) then (Equiv.Perm.sign σ : ℤ) else 0

def triUniq (T : List (Fin N × Fin N × Fin N)) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, (∀ r : Fin 3, inTri (tv t' r) t) → t' = t

instance (T : List (Fin N × Fin N × Fin N)) : Decidable (triUniq T) := by
  unfold triUniq; infer_instance

def triCoh (T : List (Fin N × Fin N × Fin N)) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, ∀ r r' : Fin 3, tv t (r + 1) = tv t' (r' + 1) →
    tv t (r + 2) = tv t' (r' + 2) → t = t'

instance (T : List (Fin N × Fin N × Fin N)) : Decidable (triCoh T) := by
  unfold triCoh; infer_instance

lemma inTri_exists {t : Fin N × Fin N × Fin N} {v : Fin N} (h : inTri v t) : ∃ r, v = tv t r := by
  rcases h with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

lemma oFun_tri {T : List (Fin N × Fin N × Fin N)} (hgood : ∀ t ∈ T, triGood t) (huniq : triUniq T)
    {t : Fin N × Fin N × Fin N} (ht : t ∈ T) (σ : Equiv.Perm (Fin 3)) :
    oFun T (fun i => bv (tv t (σ i))) = Equiv.Perm.sign σ := by
  classical
  unfold oFun
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single σ]
    · rw [if_pos rfl]
    · intro σ' _ hne
      rw [if_neg]
      intro h
      apply hne
      ext i : 1
      have := congrFun h i
      exact (tv_injective (hgood t ht) (bv_injective this)).symm
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro t' ht' hne
    apply Finset.sum_eq_zero
    intro σ' _
    rw [if_neg]
    intro h
    apply hne
    refine huniq t ht t' (List.mem_toFinset.1 ht') fun r => ?_
    have := bv_injective (congrFun h (σ'.symm r))
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact inTri_tv t _
  · intro h; exact absurd (List.mem_toFinset.2 ht) h

lemma oFun_ne_zero {T : List (Fin N × Fin N × Fin N)} {f : Fin 3 → EN N} (h : oFun T f ≠ 0) :
    ∃ t ∈ T, ∃ σ : Equiv.Perm (Fin 3), f = fun i => bv (tv t (σ i)) := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  unfold oFun
  refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun σ _ => ?_
  rw [if_neg (hcon t (List.mem_toFinset.1 ht) σ)]

lemma oFun_eq_one {T : List (Fin N × Fin N × Fin N)} (hgood : ∀ t ∈ T, triGood t)
    (huniq : triUniq T) {f : Fin 3 → EN N} (h : oFun T f = 1) :
    ∃ t ∈ T, ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧ f = fun i => bv (tv t (σ i)) := by
  obtain ⟨t, ht, σ, rfl⟩ := oFun_ne_zero (by rw [h]; exact one_ne_zero)
  rw [oFun_tri hgood huniq ht] at h
  exact ⟨t, ht, σ, Units.val_eq_one.1 h, rfl⟩

lemma oFun_comp_perm (T : List (Fin N × Fin N × Fin N)) (f : Fin 3 → EN N)
    (τ : Equiv.Perm (Fin 3)) : oFun T (f ∘ τ) = (Equiv.Perm.sign τ : ℤ) * oFun T f := by
  classical
  unfold oFun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : (f ∘ τ = fun i => bv (tv t ((Equiv.mulRight τ σ) i))) ↔
      (f = fun i => bv (tv t (σ i))) := by
    constructor
    · intro h
      funext i
      have := congrFun h (τ.symm i)
      simpa using this
    · intro h
      funext i
      simp [h]
  by_cases hf : f = fun i => bv (tv t (σ i))
  · rw [if_pos (hiff.2 hf), if_pos hf]
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul]
    ring
  · rw [if_neg (fun h => hf (hiff.1 h)), if_neg hf, mul_zero]

lemma perm3_class : ∀ σ : Equiv.Perm (Fin 3),
    (Equiv.Perm.sign σ = 1 ∧ σ 1 = σ 0 + 1 ∧ σ 2 = σ 0 + 2) ∨
    (Equiv.Perm.sign σ = -1 ∧ σ 1 = σ 0 + 2 ∧ σ 2 = σ 0 + 1) := by decide

variable [DecidableEq (EN N)]

lemma isOrderedFace_iff {T : List (Fin N × Fin N × Fin N)} (hgood : ∀ t ∈ T, triGood t)
    (f : Fin 3 → EN N) :
    (cplx T).IsOrderedFace (n := 2) f ↔
      ∃ t ∈ T, ∃ σ : Equiv.Perm (Fin 3), f = fun i => bv (tv t (σ i)) := by
  constructor
  · rintro ⟨hinj, hface⟩
    obtain ⟨a, ⟨-, t, ht, hat⟩, ha⟩ := mem_cplx_faces.1 hface
    have hmem : ∀ i, ∃ r, f i = bv (tv t r) := by
      intro i
      have h1 : f i ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ i)
      rw [ha, Finset.mem_map] at h1
      obtain ⟨w, hw, hwf⟩ := h1
      obtain ⟨r, hr⟩ := inTri_exists ((inTri_iff w t).2 (hat hw))
      exact ⟨r, by rw [← hwf, hr]; rfl⟩
    choose s hs using hmem
    have hsinj : Function.Injective s := by
      intro i j hij
      apply hinj
      rw [hs i, hs j, hij]
    have hsbij : Function.Bijective s := Finite.injective_iff_bijective.1 hsinj
    exact ⟨t, ht, Equiv.ofBijective s hsbij, funext fun i => hs i⟩
  · rintro ⟨t, ht, σ, rfl⟩
    refine ⟨fun i j hij => σ.injective (tv_injective (hgood t ht) (bv_injective hij)), ?_⟩
    refine mem_cplx_faces.2 ⟨triSet t, ⟨triSet_nonempty t, t, ht, subset_rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨tv t (σ i), (inTri_iff _ _).1 (inTri_tv t _), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r, hr⟩ := inTri_exists ((inTri_iff w t).2 hw)
      exact ⟨σ.symm r, by rw [Equiv.apply_symm_apply, hr]; rfl⟩

def cOrient (T : List (Fin N × Fin N × Fin N)) (hgood : ∀ t ∈ T, triGood t) (huniq : triUniq T)
    (hcoh : triCoh T) : (cplx T).Orientation 2 where
  toFun := oFun T
  toFun_eq_zero f hf := by
    by_contra h
    exact hf ((isOrderedFace_iff hgood f).2 (oFun_ne_zero h))
  toFun_eq_one_or f hf := by
    obtain ⟨t, ht, σ, rfl⟩ := (isOrderedFace_iff hgood f).1 hf
    rw [oFun_tri hgood huniq ht]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  toFun_comp_perm f σ := oFun_comp_perm T f σ
  opposite a b g hab _ ha hb := by
    obtain ⟨t, ht, σ, hσ⟩ := (isOrderedFace_iff hgood _).1 ha
    obtain ⟨t', ht', σ', hσ'⟩ := (isOrderedFace_iff hgood _).1 hb
    rw [hσ, hσ', oFun_tri hgood huniq ht, oFun_tri hgood huniq ht']
    have h0 : a = bv (tv t (σ 0)) := congrFun hσ 0
    have h0' : b = bv (tv t' (σ' 0)) := congrFun hσ' 0
    have h1 : tv t (σ 1) = tv t' (σ' 1) :=
      bv_injective ((congrFun hσ 1).symm.trans (congrFun hσ' 1))
    have h2 : tv t (σ 2) = tv t' (σ' 2) :=
      bv_injective ((congrFun hσ 2).symm.trans (congrFun hσ' 2))
    have hne : Equiv.Perm.sign σ ≠ Equiv.Perm.sign σ' := by
      intro hs
      have key : ∀ r r' : Fin 3, tv t (r + 1) = tv t' (r' + 1) → tv t (r + 2) = tv t' (r' + 2) →
          σ 0 = r → σ' 0 = r' → False := by
        intro r r' e1 e2 e3 e4
        obtain rfl := hcoh t ht t' ht' r r' e1 e2
        have e5 : r + 1 = r' + 1 := tv_injective (hgood t ht) e1
        have e6 : r = r' := add_right_cancel e5
        apply hab
        rw [h0, h0', e3, e4, e6]
      rcases perm3_class σ with ⟨s1, a1, a2⟩ | ⟨s1, a1, a2⟩ <;>
        rcases perm3_class σ' with ⟨s2, b1, b2⟩ | ⟨s2, b1, b2⟩
      · exact key (σ 0) (σ' 0) (by rw [← a1, ← b1]; exact h1) (by rw [← a2, ← b2]; exact h2) rfl rfl
      · rw [s1, s2] at hs; exact absurd hs (by decide)
      · rw [s1, s2] at hs; exact absurd hs (by decide)
      · exact key (σ 0) (σ' 0) (by rw [← a2, ← b2]; exact h2) (by rw [← a1, ← b1]; exact h1) rfl rfl
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e']; rfl
    · rw [e, e']; rfl
    · exact absurd (e.trans e'.symm) hne

end Orient

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Bdry

variable {N : ℕ}

def paramV (c : Fin 4 → Fin N) (ξ : Fin 3 →₀ ℝ) : EN N :=
  ξ 0 • bv (c 0) + max (ξ 1 - ξ 2) 0 • bv (c 1) + (2 * min (ξ 1) (ξ 2)) • bv (c 2) +
    max (ξ 2 - ξ 1) 0 • bv (c 3)

lemma paramV_L (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (h2 : ξ 2 = 0) (h1 : 0 ≤ ξ 1) :
    paramV c ξ = ξ 0 • bv (c 0) + ξ 1 • bv (c 1) := by
  unfold paramV
  rw [h2, sub_zero, max_eq_left h1, min_eq_right h1, zero_sub, max_eq_right (by linarith),
    mul_zero, zero_smul, zero_smul, add_zero, add_zero]

lemma paramV_M1 (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (h0 : ξ 0 = 0) (h : ξ 2 ≤ ξ 1) :
    paramV c ξ = (ξ 1 - ξ 2) • bv (c 1) + (2 * ξ 2) • bv (c 2) := by
  unfold paramV
  rw [h0, max_eq_left (by linarith), min_eq_right h, max_eq_right (by linarith), zero_smul,
    zero_smul, zero_add, add_zero]

lemma paramV_M2 (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (h0 : ξ 0 = 0) (h : ξ 1 ≤ ξ 2) :
    paramV c ξ = (2 * ξ 1) • bv (c 2) + (ξ 2 - ξ 1) • bv (c 3) := by
  unfold paramV
  rw [h0, max_eq_right (by linarith), min_eq_left h, max_eq_left (by linarith), zero_smul,
    zero_smul, zero_add, zero_add]

lemma paramV_R (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (h1 : ξ 1 = 0) (h2 : 0 ≤ ξ 2) :
    paramV c ξ = ξ 2 • bv (c 3) + ξ 0 • bv (c 0) := by
  unfold paramV
  rw [h1, zero_sub, max_eq_right (by linarith), min_eq_left h2, sub_zero, max_eq_left h2,
    mul_zero, zero_smul, zero_smul, add_zero, add_zero, add_comm]

lemma pair_mem_hullSet (a b : Fin N) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • (bv a : EN N) + t • bv b ∈ hullSet {a, b} :=
  convex_hullSet _ (bv_mem_hullSet (Finset.mem_insert_self a _))
    (bv_mem_hullSet (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hs ht hst

lemma hullSet_pair {a b : Fin N} (hab : a ≠ b) {y : EN N} (hy : y ∈ hullSet {a, b}) :
    y = y a • bv a + y b • bv b ∧ y a + y b = 1 ∧ 0 ≤ y a ∧ 0 ≤ y b := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hsum : ∑ i, y i = y a + y b := by
    rw [← Finset.sum_subset (Finset.subset_univ {a, b})
      (fun i _ hi => h3 i hi), Finset.sum_pair hab]
  refine ⟨?_, by rw [← hsum]; exact h2, h1 a, h1 b⟩
  conv_lhs => rw [← sum_smul_bv y]
  rw [← Finset.sum_subset (Finset.subset_univ {a, b})
    (fun i _ hi => by rw [h3 i hi, zero_smul]), Finset.sum_pair hab]

lemma paramV_mem_edge (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) :
    ∃ i : Fin 4, paramV c ξ ∈ hullSet {c i, c (i + 1)} := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  rcases hz with hz | hz | hz
  · rcases le_total (ξ 2) (ξ 1) with hle | hle
    · refine ⟨1, ?_⟩
      rw [paramV_M1 c hz hle]
      exact pair_mem_hullSet _ _ (by linarith) (by linarith) (by linarith)
    · refine ⟨2, ?_⟩
      rw [paramV_M2 c hz hle]
      exact pair_mem_hullSet _ _ (by linarith) (by linarith) (by linarith)
  · refine ⟨3, ?_⟩
    rw [paramV_R c hz h2]
    exact pair_mem_hullSet _ _ h2 h0 (by linarith)
  · refine ⟨0, ?_⟩
    rw [paramV_L c hz h1]
    exact pair_mem_hullSet _ _ h0 h1 (by linarith)

def mk3 (a b c : ℝ) : Fin 3 →₀ ℝ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] lemma mk3_zero (a b c : ℝ) : mk3 a b c 0 = a := by
  simp [mk3]

@[simp] lemma mk3_one (a b c : ℝ) : mk3 a b c 1 = b := by
  simp [mk3]

@[simp] lemma mk3_two (a b c : ℝ) : mk3 a b c 2 = c := by
  simp [mk3]

lemma edge_sub_range' (c : Fin 4 → Fin N) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (i : Fin 4) : ∃ ξ ∈ B2, paramV c ξ = s • bv (c i) + t • bv (c (i + 1)) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · show ∃ ξ ∈ B2, paramV c ξ = s • bv (c 0) + t • bv (c 1)
    refine ⟨mk3 s t 0, ⟨⟨by simpa using hs, by simpa using ht, by simp⟩,
      by simpa using hst, Or.inr (Or.inr (by simp))⟩, ?_⟩
    rw [paramV_L c (by simp) (by simpa using ht)]
    simp only [mk3_zero, mk3_one]
  · show ∃ ξ ∈ B2, paramV c ξ = s • bv (c 1) + t • bv (c 2)
    refine ⟨mk3 0 (s + t / 2) (t / 2), ⟨⟨by simp, ?_, ?_⟩, ?_, Or.inl (by simp)⟩, ?_⟩
    · simp only [mk3_one]; linarith
    · simp only [mk3_two]; linarith
    · simp only [mk3_zero, mk3_one, mk3_two]; linarith
    · rw [paramV_M1 c (by simp) (by simp only [mk3_one, mk3_two]; linarith)]
      simp only [mk3_one, mk3_two]
      have e1 : s + t / 2 - t / 2 = s := by ring
      have e2 : 2 * (t / 2) = t := by ring
      rw [e1, e2]
  · show ∃ ξ ∈ B2, paramV c ξ = s • bv (c 2) + t • bv (c 3)
    refine ⟨mk3 0 (s / 2) (t + s / 2), ⟨⟨by simp, ?_, ?_⟩, ?_, Or.inl (by simp)⟩, ?_⟩
    · simp only [mk3_one]; linarith
    · simp only [mk3_two]; linarith
    · simp only [mk3_zero, mk3_one, mk3_two]; linarith
    · rw [paramV_M2 c (by simp) (by simp only [mk3_one, mk3_two]; linarith)]
      simp only [mk3_one, mk3_two]
      have e1 : t + s / 2 - s / 2 = t := by ring
      have e2 : 2 * (s / 2) = s := by ring
      rw [e1, e2]
  · show ∃ ξ ∈ B2, paramV c ξ = s • bv (c 3) + t • bv (c 0)
    refine ⟨mk3 t 0 s, ⟨⟨by simpa using ht, by simp, by simpa using hs⟩,
      by simp only [mk3_zero, mk3_one, mk3_two]; linarith, Or.inr (Or.inl (by simp))⟩, ?_⟩
    rw [paramV_R c (by simp) (by simpa using hs)]
    simp only [mk3_zero, mk3_two]

lemma edge_sub_range (c : Fin 4 → Fin N) (hc : Function.Injective c) (i : Fin 4) {y : EN N}
    (hy : y ∈ hullSet {c i, c (i + 1)}) : ∃ ξ ∈ B2, paramV c ξ = y := by
  have hii : ∀ k : Fin 4, k ≠ k + 1 := by decide
  have hne : c i ≠ c (i + 1) := fun h => hii i (hc h)
  obtain ⟨hy1, hsum, hs, ht⟩ := hullSet_pair hne hy
  rw [hy1]
  exact edge_sub_range' c hs ht hsum i

structure BdryOK {ι : Type} (T : List (Fin N × Fin N × Fin N)) (cyc : ι → Fin 4 → Fin N) :
    Prop where
  inj : ∀ j, Function.Injective (cyc j)
  disj : ∀ j j' i i', cyc j i = cyc j' i' → j = j'
  edge : ∀ j i, ∃ t ∈ T, ∃ r : Fin 3, tv t (r + 1) = cyc j i ∧ tv t (r + 2) = cyc j (i + 1) ∧
      ∀ t' ∈ T, inTri (cyc j i) t' → inTri (cyc j (i + 1)) t' → t' = t
  other : ∀ t ∈ T, ∀ r : Fin 3,
      (∃ j i, (tv t (r + 1) = cyc j i ∧ tv t (r + 2) = cyc j (i + 1)) ∨
        (tv t (r + 2) = cyc j i ∧ tv t (r + 1) = cyc j (i + 1))) ∨
      (∃ t' ∈ T, t' ≠ t ∧ inTri (tv t (r + 1)) t' ∧ inTri (tv t (r + 2)) t')

lemma cyc_ne {ι : Type} {T : List (Fin N × Fin N × Fin N)} {cyc : ι → Fin 4 → Fin N}
    (hb : BdryOK T cyc) (j : ι) (i : Fin 4) : cyc j i ≠ cyc j (i + 1) := by
  have hii : ∀ k : Fin 4, k ≠ k + 1 := by decide
  exact fun h => hii i (hb.inj j h)

lemma cyc_edge_face {ι : Type} {T : List (Fin N × Fin N × Fin N)} {cyc : ι → Fin 4 → Fin N}
    (hgood : ∀ t ∈ T, triGood t) (hb : BdryOK T cyc) (j : ι) (i : Fin 4) :
    (({cyc j i, cyc j (i + 1)} : Finset (Fin N)).map bvEmb) ∈ ((cplx T).boundary 2).faces := by
  obtain ⟨t, ht, r, h1, h2, huni⟩ := hb.edge j i
  have hat : ({cyc j i, cyc j (i + 1)} : Finset (Fin N)) ⊆ triSet t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [← h1]; exact (inTri_iff _ _).1 (inTri_tv t _)
    · rw [← h2]; exact (inTri_iff _ _).1 (inTri_tv t _)
  have hu : (({cyc j i, cyc j (i + 1)} : Finset (Fin N)).map bvEmb) ∈ (cplx T).faces :=
    mem_cplx_faces.2 ⟨_, ⟨⟨_, Finset.mem_insert_self _ _⟩, t, ht, hat⟩, rfl⟩
  refine ⟨hu, _, hu, subset_rfl, by rw [Finset.card_map]; exact Finset.card_pair (cyc_ne hb j i),
    (triSet t).map bvEmb, ⟨mem_cplx_faces.2 ⟨_, ⟨triSet_nonempty t, t, ht, subset_rfl⟩, rfl⟩,
      Finset.map_subset_map.2 hat, by rw [Finset.card_map, triSet_card (hgood t ht)]⟩, ?_⟩
  rintro w ⟨hw, huw, hwc⟩
  obtain ⟨c, ⟨-, t'', ht'', hct⟩, rfl⟩ := mem_cplx_faces.1 hw
  rw [Finset.card_map] at hwc
  have hc : c = triSet t'' :=
    Finset.eq_of_subset_of_card_le hct (by rw [triSet_card (hgood t'' ht''), hwc])
  have hac : ({cyc j i, cyc j (i + 1)} : Finset (Fin N)) ⊆ c := Finset.map_subset_map.1 huw
  have e := huni t'' ht''
    ((inTri_iff _ _).2 (hc ▸ hac (Finset.mem_insert_self _ _)))
    ((inTri_iff _ _).2 (hc ▸ hac (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  rw [hc, e]

lemma mem_boundary_space {ι : Type} {T : List (Fin N × Fin N × Fin N)} {cyc : ι → Fin 4 → Fin N}
    (hgood : ∀ t ∈ T, triGood t) (huniq : triUniq T) (hb : BdryOK T cyc) {y : EN N} :
    y ∈ ((cplx T).boundary 2).space ↔ ∃ j i, y ∈ hullSet {cyc j i, cyc j (i + 1)} := by
  constructor
  · rw [mem_space_iff]
    rintro ⟨s, ⟨-, u, hu, hsu, hcard, hex⟩, hy⟩
    obtain ⟨a, ⟨-, t₀, ht₀, hat⟩, rfl⟩ := mem_cplx_faces.1 hu
    rw [Finset.card_map] at hcard
    have hyu : y ∈ hullSet a := by
      rw [← convexHull_map_bv]
      exact convexHull_mono (Finset.coe_subset.2 hsu) hy
    obtain ⟨r, hr⟩ : ∃ r, tv t₀ r ∉ a := by
      by_contra hcon
      push Not at hcon
      have hsub : triSet t₀ ⊆ a := fun x hx => by
        obtain ⟨r, rfl⟩ := inTri_exists ((inTri_iff x t₀).2 hx)
        exact hcon r
      have hle := Finset.card_le_card hsub
      rw [triSet_card (hgood t₀ ht₀)] at hle
      omega
    have h3 : ∀ r r' : Fin 3, r' ≠ r → r' = r + 1 ∨ r' = r + 2 := by decide
    have ha : a = {tv t₀ (r + 1), tv t₀ (r + 2)} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨r', rfl⟩ := inTri_exists ((inTri_iff x t₀).2 (hat hx))
        have hne : r' ≠ r := fun h => hr (h ▸ hx)
        rcases h3 r r' hne with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [hcard]; exact Finset.card_le_two
    rcases hb.other t₀ ht₀ r with ⟨j, i, h | h⟩ | ⟨t', ht', hne, h1, h2⟩
    · exact ⟨j, i, by rw [← h.1, ← h.2, ← ha]; exact hyu⟩
    · exact ⟨j, i, by rw [← h.1, ← h.2, Finset.pair_comm, ← ha]; exact hyu⟩
    · exfalso
      have hat' : a ⊆ triSet t' := by
        rw [ha]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (inTri_iff _ _).1 h1
        · exact (inTri_iff _ _).1 h2
      have hw0 : (triSet t₀).map bvEmb ∈ (cplx T).faces ∧ a.map bvEmb ⊆ (triSet t₀).map bvEmb ∧
          ((triSet t₀).map bvEmb).card = 2 + 1 :=
        ⟨mem_cplx_faces.2 ⟨_, ⟨triSet_nonempty _, t₀, ht₀, subset_rfl⟩, rfl⟩,
          Finset.map_subset_map.2 hat, by rw [Finset.card_map, triSet_card (hgood t₀ ht₀)]⟩
      have hw1 : (triSet t').map bvEmb ∈ (cplx T).faces ∧ a.map bvEmb ⊆ (triSet t').map bvEmb ∧
          ((triSet t').map bvEmb).card = 2 + 1 :=
        ⟨mem_cplx_faces.2 ⟨_, ⟨triSet_nonempty _, t', ht', subset_rfl⟩, rfl⟩,
          Finset.map_subset_map.2 hat', by rw [Finset.card_map, triSet_card (hgood t' ht')]⟩
      have heq := hex.unique hw0 hw1
      rw [Finset.map_inj] at heq
      apply hne
      exact huniq t₀ ht₀ t' ht' fun r => by
        rw [inTri_iff, heq]; exact (inTri_iff _ _).1 (inTri_tv t' r)
  · rintro ⟨j, i, hy⟩
    rw [mem_space_iff]
    exact ⟨_, cyc_edge_face hgood hb j i, by rw [convexHull_map_bv]; exact hy⟩

lemma paramV_apply (c : Fin 4 → Fin N) (hc : Function.Injective c) (ξ : Fin 3 →₀ ℝ) :
    (paramV c ξ) (c 0) = ξ 0 ∧ (paramV c ξ) (c 1) = max (ξ 1 - ξ 2) 0 ∧
      (paramV c ξ) (c 2) = 2 * min (ξ 1) (ξ 2) ∧ (paramV c ξ) (c 3) = max (ξ 2 - ξ 1) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [paramV, bv_apply, hc.eq_iff]

lemma min_add_max (a b : ℝ) : a = min a b + max (a - b) 0 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

lemma paramV_inj (c : Fin 4 → Fin N) (hc : Function.Injective c) {ξ ξ' : Fin 3 →₀ ℝ}
    (h : paramV c ξ = paramV c ξ') : ξ = ξ' := by
  obtain ⟨a0, a1, a2, a3⟩ := paramV_apply c hc ξ
  obtain ⟨b0, b1, b2, b3⟩ := paramV_apply c hc ξ'
  rw [h] at a0 a1 a2 a3
  have e0 : ξ 0 = ξ' 0 := a0.symm.trans b0
  have e1 : max (ξ 1 - ξ 2) 0 = max (ξ' 1 - ξ' 2) 0 := a1.symm.trans b1
  have e2 : min (ξ 1) (ξ 2) = min (ξ' 1) (ξ' 2) := by
    have := a2.symm.trans b2; linarith
  have e3 : max (ξ 2 - ξ 1) 0 = max (ξ' 2 - ξ' 1) 0 := a3.symm.trans b3
  have f1 : ξ 1 = ξ' 1 := by
    rw [min_add_max (ξ 1) (ξ 2), min_add_max (ξ' 1) (ξ' 2), e1, e2]
  have f2 : ξ 2 = ξ' 2 := by
    rw [min_add_max (ξ 2) (ξ 1), min_add_max (ξ' 2) (ξ' 1), e3, min_comm, e2, min_comm]
  ext k
  fin_cases k
  · exact e0
  · exact f1
  · exact f2

lemma paramV_ne {c c' : Fin 4 → Fin N} (hcc : ∀ i i', c i ≠ c' i') {ξ ξ' : Fin 3 →₀ ℝ}
    (hξ : ξ ∈ B2) (hξ' : ξ' ∈ B2) : paramV c ξ ≠ paramV c' ξ' := by
  intro h
  obtain ⟨i, hi⟩ := paramV_mem_edge c hξ
  obtain ⟨i', hi'⟩ := paramV_mem_edge c' hξ'
  rw [← h] at hi'
  obtain ⟨v, hv⟩ : ∃ v, (paramV c ξ) v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hi.2.1
    rw [Finset.sum_eq_zero (fun v _ => hcon v)] at this
    exact zero_ne_one this
  have h1 : v ∈ ({c i, c (i + 1)} : Finset (Fin N)) := by
    by_contra hn; exact hv (hi.2.2 v hn)
  have h2 : v ∈ ({c' i', c' (i' + 1)} : Finset (Fin N)) := by
    by_contra hn; exact hv (hi'.2.2 v hn)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> exact hcc _ _ h2

end Bdry

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section ParamPL

variable {N : ℕ}

def paramLin (c : Fin 4 → Fin N) : Fin 4 → ((Fin 3 →₀ ℝ) →ₗ[ℝ] EN N) :=
  ![(Finsupp.lapply 0).smulRight (bv (c 0)) + (Finsupp.lapply 1).smulRight (bv (c 1)),
    LinearMap.smulRight (Finsupp.lapply 1 - Finsupp.lapply 2 : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ) (bv (c 1)) +
      LinearMap.smulRight ((2 : ℝ) • Finsupp.lapply 2 : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ) (bv (c 2)),
    LinearMap.smulRight ((2 : ℝ) • Finsupp.lapply 1 : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ) (bv (c 2)) +
      LinearMap.smulRight (Finsupp.lapply 2 - Finsupp.lapply 1 : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ) (bv (c 3)),
    (Finsupp.lapply 2).smulRight (bv (c 3)) + (Finsupp.lapply 0).smulRight (bv (c 0))]

lemma stdSimplexBoundary2_finite : (stdSimplexBoundary 2).faces.Finite :=
  (Set.toFinite {a : Finset (Fin 3) | a.Nonempty ∧ a ≠ Finset.univ}).image _

lemma paramV_isPL (c : Fin 4 → Fin N) :
    (stdSimplexBoundary 2).IsPLMap (fun x => paramV c (x : Fin 3 →₀ ℝ)) := by
  have h2 : 0 < 2 := by norm_num
  refine ⟨stdSimplexBoundary2_finite, Tcyc 2 h2, gFaces_finite _ _,
    (Tcyc_space 2 h2).trans stdSimplexBoundary2_space.symm, fun s hs => ?_⟩
  obtain ⟨v, w, hvw, hsub⟩ := gFaces_hull_sub (cEdge_nb 2) hs
  have hv4 : ∀ u : Fin (2 + 2), u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  have hseg : ∀ x : (stdSimplexBoundary 2).space, (x : Fin 3 →₀ ℝ) ∈ convexHull ℝ (s : Set _) →
      (x : Fin 3 →₀ ℝ) ∈ segment ℝ (qCyc 2 v) (qCyc 2 w) := fun x hx => by
    rw [← convexHull_pair]; exact convexHull_mono hsub hx
  refine ⟨(paramLin c v).toAffineMap, fun x hx => ?_⟩
  have hx' := (qCyc_seg h2 hvw _).1 (hseg x hx)
  show paramV c (x : Fin 3 →₀ ℝ) = paramLin c v (x : Fin 3 →₀ ℝ)
  rcases hv4 v with rfl | rfl | rfl | rfl
  · rcases hx' with ⟨-, a0, a1, a2, a3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [paramV_L c a3 a1]
      simp [paramLin]
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · rcases hx' with ⟨h1, -⟩ | ⟨-, -, a0, a1, a2, a3⟩ | ⟨h1, -⟩
    · exact absurd h1 (by decide)
    · have a2' : (x : Fin 3 →₀ ℝ) 2 * 2 ≤ 1 := by simpa using a2
      rw [paramV_M1 c a3 (by linarith)]
      simp [paramLin]
    · exact absurd h1 (by decide)
  · rcases hx' with ⟨h1, -⟩ | ⟨-, -, a0, a1, a2, a3⟩ | ⟨h1, -⟩
    · exact absurd h1 (by decide)
    · have a1' : (1 : ℝ) ≤ (x : Fin 3 →₀ ℝ) 2 * 2 := by
        have : ((2 : ℕ) : ℝ) - 1 ≤ (x : Fin 3 →₀ ℝ) 2 * 2 := by simpa using a1
        norm_num at this
        linarith
      rw [paramV_M2 c a3 (by linarith)]
      simp [paramLin]
    · exact absurd h1 (by decide)
  · rcases hx' with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, a0, a1, a2, a3⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rw [paramV_R c a3 (by linarith)]
      simp [paramLin]

lemma qCyc2_eq : qCyc 2 0 = mk3 1 0 0 ∧ qCyc 2 1 = mk3 0 1 0 ∧ qCyc 2 2 = mk3 0 (1 / 2) (1 / 2) ∧
    qCyc 2 3 = mk3 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext k
    fin_cases k <;> simp [qCyc, pt2, mk3] <;> norm_num

lemma single_eq_mk3 : Finsupp.single (0 : Fin 3) (1 : ℝ) = mk3 1 0 0 ∧
    Finsupp.single (1 : Fin 3) (1 : ℝ) = mk3 0 1 0 ∧ Finsupp.single (2 : Fin 3) (1 : ℝ) = mk3 0 0 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mk3]

lemma mk3_mem_B2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hz : a = 0 ∨ b = 0 ∨ c = 0) : mk3 a b c ∈ B2 := by
  refine ⟨⟨by simpa using ha, by simpa using hb, by simpa using hc⟩, by simpa using hsum, ?_⟩
  simpa using hz

lemma qCyc2_mem (v : Fin 4) : qCyc 2 v ∈ (stdSimplexBoundary 2).space := by
  rw [stdSimplexBoundary2_space]
  obtain ⟨e0, e1, e2, e3⟩ := qCyc2_eq
  have hv4 : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  rcases hv4 v with rfl | rfl | rfl | rfl
  · rw [e0]; exact mk3_mem_B2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [e1]; exact mk3_mem_B2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [e2]; exact mk3_mem_B2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [e3]; exact mk3_mem_B2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma paramV_qCyc (c : Fin 4 → Fin N) (v : Fin 4) : paramV c (qCyc 2 v) = bv (c v) := by
  obtain ⟨e0, e1, e2, e3⟩ := qCyc2_eq
  have hv4 : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  rcases hv4 v with rfl | rfl | rfl | rfl
  · rw [e0, paramV_L c (by simp) (by simp)]; simp
  · rw [e1, paramV_L c (by simp) (by simp)]; simp
  · rw [e2, paramV_M1 c (by simp) (by simp)]; simp
  · rw [e3, paramV_R c (by simp) (by simp)]; simp

def Qpt (v : Fin 4) : stdPLCircle := ⟨qCyc 2 v, qCyc2_mem v⟩

lemma Qpt_forward (v : Fin 4) : stdPLCircle.IsForward (Qpt v) (Qpt (v + 1)) := by
  obtain ⟨e0, e1, e2, e3⟩ := qCyc2_eq
  obtain ⟨s0, s1, s2⟩ := single_eq_mk3
  have hv4 : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  rcases hv4 v with rfl | rfl | rfl | rfl
  · refine ⟨0, 0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_zero]; exact e0.trans s0.symm
    · rw [AffineMap.lineMap_apply_one]; exact e1.trans s1.symm
  · refine ⟨1, 0, 1 / 2, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_zero]; exact e1.trans s1.symm
    · show qCyc 2 2 = _
      rw [e2, AffineMap.lineMap_apply_module]
      show _ = (1 - 1 / 2 : ℝ) • Finsupp.single (1 : Fin 3) (1 : ℝ) + (1 / 2 : ℝ) • Finsupp.single (2 : Fin 3) (1 : ℝ)
      rw [s1, s2]
      ext k
      fin_cases k <;> norm_num [mk3]
  · refine ⟨1, 1 / 2, 1, by norm_num, by norm_num, le_rfl, ?_, ?_⟩
    · show qCyc 2 2 = _
      rw [e2, AffineMap.lineMap_apply_module]
      show _ = (1 - 1 / 2 : ℝ) • Finsupp.single (1 : Fin 3) (1 : ℝ) + (1 / 2 : ℝ) • Finsupp.single (2 : Fin 3) (1 : ℝ)
      rw [s1, s2]
      ext k
      fin_cases k <;> norm_num [mk3]
    · rw [AffineMap.lineMap_apply_one]; exact e3.trans s2.symm
  · refine ⟨2, 0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_zero]; exact e3.trans s2.symm
    · rw [AffineMap.lineMap_apply_one]; exact e0.trans s0.symm

lemma Qpt_cover (z : stdPLCircle) :
    ∃ v : Fin 4, (z : Fin 3 →₀ ℝ) ∈ segment ℝ (Qpt v : Fin 3 →₀ ℝ) (Qpt (v + 1) : Fin 3 →₀ ℝ) := by
  have h2 : 0 < 2 := by norm_num
  have hz : (z : Fin 3 →₀ ℝ) ∈ (Tcyc 2 h2).space := by
    rw [Tcyc_space, ← stdSimplexBoundary2_space]; exact z.2
  rw [mem_space_iff] at hz
  obtain ⟨s, hs, hzs⟩ := hz
  obtain ⟨v, w, hvw, hsub⟩ := gFaces_hull_sub (cEdge_nb 2) hs
  have hw : ∀ v w : Fin (2 + 2), cEdge 2 v w → w = v + 1 := by unfold cEdge; decide
  obtain rfl := hw v w hvw
  refine ⟨v, ?_⟩
  rw [← convexHull_pair]
  exact convexHull_mono hsub hzs

end ParamPL

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

structure SData (N : ℕ) (ι : Type) where
  tris : List (Fin N × Fin N × Fin N)
  cyc : ι → Fin 4 → Fin N
  lk : Fin N → Bool × List (Fin N)

structure SData.Valid {N : ℕ} {ι : Type} (D : SData N ι) : Prop where
  good : ∀ t ∈ D.tris, triGood t
  uniq : triUniq D.tris
  coh : triCoh D.tris
  link : ∀ v, (∃ t ∈ D.tris, inTri v t) →
    if (D.lk v).1 then linkClosed D.tris v (D.lk v).2 else linkOpen D.tris v (D.lk v).2
  bdry : BdryOK D.tris D.cyc
  cert : ∃ U V, PLIntersection.IsCrossingTable (D.tris.map triSet)
    (PLIntersection.listSign (D.tris.map tv)) U V

lemma circ_mem_B2 (ξ : stdPLCircle) : (ξ : Fin 3 →₀ ℝ) ∈ B2 :=
  stdSimplexBoundary2_space ▸ ξ.2

namespace SData

variable {N : ℕ} {ι : Type} (D : SData N ι)

abbrev K : SimplicialComplex ℝ (EN N) := cplx D.tris

abbrev X : Type := ↥(D.K.space)

variable {D}

lemma cyc_edge_sub (h : D.Valid) (j : ι) (i : Fin 4) :
    ∃ t ∈ D.tris, ({D.cyc j i, D.cyc j (i + 1)} : Finset (Fin N)) ⊆ triSet t := by
  obtain ⟨t, ht, r, h1, h2, -⟩ := h.bdry.edge j i
  refine ⟨t, ht, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [← h1]; exact (inTri_iff _ _).1 (inTri_tv t _)
  · rw [← h2]; exact (inTri_iff _ _).1 (inTri_tv t _)

lemma paramV_mem (h : D.Valid) (j : ι) (ξ : stdPLCircle) :
    paramV (D.cyc j) (ξ : Fin 3 →₀ ℝ) ∈ D.K.space := by
  obtain ⟨i, hi⟩ := paramV_mem_edge (D.cyc j) (circ_mem_B2 ξ)
  obtain ⟨t, ht, hsub⟩ := cyc_edge_sub h j i
  exact mem_cplx_space.2 ⟨t, ht, hullSet_mono hsub hi⟩

def param (h : D.Valid) (j : ι) (ξ : stdPLCircle) : D.X :=
  ⟨paramV (D.cyc j) (ξ : Fin 3 →₀ ℝ), paramV_mem h j ξ⟩

lemma param_injective (h : D.Valid) (j : ι) : Function.Injective (param h j) := by
  intro ξ ξ' heq
  exact Subtype.ext (paramV_inj _ (h.bdry.inj j) (congrArg Subtype.val heq))

lemma param_disjoint (h : D.Valid) :
    Pairwise fun i j => Disjoint (range (param h i)) (range (param h j)) := by
  intro i j hij
  refine Set.disjoint_iff_forall_ne.2 ?_
  rintro x ⟨ξ, hξ⟩ y ⟨ξ', hξ'⟩ hxy
  have e : paramV (D.cyc i) (ξ : Fin 3 →₀ ℝ) = paramV (D.cyc j) (ξ' : Fin 3 →₀ ℝ) :=
    congrArg Subtype.val ((hξ.trans hxy).trans hξ'.symm)
  exact paramV_ne (fun a b hab => hij (h.bdry.disj _ _ _ _ hab)) (circ_mem_B2 ξ)
    (circ_mem_B2 ξ') e

lemma iUnion_range_param (h : D.Valid) :
    ⋃ i, range (param h i) = {x : D.X | (x : EN N) ∈ (D.K.boundary 2).space} := by
  ext x
  simp only [mem_iUnion, mem_range]
  show (∃ i y, param h i y = x) ↔ (x : EN N) ∈ (D.K.boundary 2).space
  constructor
  · rintro ⟨j, ξ, rfl⟩
    obtain ⟨i, hi⟩ := paramV_mem_edge (D.cyc j) (circ_mem_B2 ξ)
    exact (mem_boundary_space h.good h.uniq h.bdry).2 ⟨j, i, hi⟩
  · intro hx
    obtain ⟨j, i, hi⟩ := (mem_boundary_space h.good h.uniq h.bdry).1 hx
    obtain ⟨ξ, hξ, hξx⟩ := edge_sub_range (D.cyc j) (h.bdry.inj j) i hi
    exact ⟨j, ⟨ξ, stdSimplexBoundary2_space ▸ hξ⟩, Subtype.ext hξx⟩

lemma sign_addLeft : ∀ r : Fin 3, Equiv.Perm.sign (Equiv.addLeft r) = 1 := by decide

lemma oFun_rot (h : D.Valid) {t : Fin N × Fin N × Fin N} (ht : t ∈ D.tris) (r : Fin 3) :
    oFun D.tris ![bv (tv t r), bv (tv t (r + 1)), bv (tv t (r + 2))] = 1 := by
  have e : (![bv (tv t r), bv (tv t (r + 1)), bv (tv t (r + 2))] : Fin 3 → EN N) =
      fun k => bv (tv t ((Equiv.addLeft r) k)) := by
    funext k
    fin_cases k
    · simp
    · rfl
    · rfl
  rw [e, oFun_tri h.good h.uniq ht, sign_addLeft]
  rfl

lemma param_orientation [DecidableEq (EN N)] (h : D.Valid) (i : ι) :
    ∃ S : Finset (stdPLCircle × stdPLCircle),
      (∀ z : stdPLCircle, ∃ xy ∈ S,
        (z : Fin (2 + 1) →₀ ℝ) ∈ segment ℝ (xy.1 : Fin (2 + 1) →₀ ℝ) xy.2) ∧
      ∀ xy ∈ S, stdPLCircle.IsForward xy.1 xy.2 ∧ ∃ a p q, oFun D.tris ![a, p, q] = 1 ∧
        ({p, q} : Finset _) ∈ (D.K.boundary 2).faces ∧
        IsForwardOnSegment p q (param h i xy.1 : EN N) (param h i xy.2 : EN N) := by
  classical
  refine ⟨Finset.univ.image (fun v : Fin 4 => (Qpt v, Qpt (v + 1))), fun z => ?_, fun xy hxy => ?_⟩
  · obtain ⟨v, hv⟩ := Qpt_cover z
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v), hv⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hxy
    refine ⟨Qpt_forward v, ?_⟩
    obtain ⟨t, ht, r, h1, h2, -⟩ := h.bdry.edge i v
    refine ⟨bv (tv t r), bv (D.cyc i v), bv (D.cyc i (v + 1)), ?_, ?_, ?_⟩
    · rw [← h1, ← h2]; exact oFun_rot h ht r
    · have := cyc_edge_face h.good h.bdry i v
      rw [Finset.map_insert, Finset.map_singleton] at this
      exact this
    · refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
      · rw [AffineMap.lineMap_apply_zero]; exact paramV_qCyc _ v
      · rw [AffineMap.lineMap_apply_one]; exact paramV_qCyc _ (v + 1)

open Classical in
def toES (D : SData N ι) (h : D.Valid) : ExtendedSurface where
  carrier := D.X
  pl :=
    { N := N
      complex := D.K
      isCombinatorialManifoldWithBoundary := cplx_isManifold D.tris D.lk h.good h.link
      homeo := Homeomorph.refl _ }
  orientation := cOrient D.tris h.good h.uniq h.coh
  boundaryIndex := ι
  param := param h
  param_injective := param_injective h
  param_isPLMap := fun i => paramV_isPL (D.cyc i)
  param_disjoint := param_disjoint h
  iUnion_range_param := (iUnion_range_param h).trans (Set.image_id _).symm
  param_orientation := param_orientation h
  form := 0
  form_isAlt := fun _ => rfl
  form_isPLIntersectionForm := (PLIntersection.isPLIntersectionForm_zero_iff _ _).2
    fun c hc d hd => by
      obtain ⟨U, V, hUV⟩ := h.cert
      refine PLIntersection.crossing_eq_zero_of_table _ _ bvEmb (fun t ht => ?_) (fun s hs => ?_)
        (fun t ht u w a huw hu hw ha => ?_) hUV hc hd
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
        exact Finset.card_le_three
      · obtain ⟨a, ⟨-, t, ht, hat⟩, rfl⟩ := mem_cplx_faces.1 hs
        exact ⟨triSet t, List.mem_map_of_mem ht, Finset.map_subset_map.2 hat⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        have himg : Finset.univ.image (tv x) = triSet x := by
          ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and, triSet, Finset.mem_insert,
            Finset.mem_singleton, tv, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
            Matrix.cons_val, eq_comm]
          tauto
        refine PLIntersection.orientation_eq_listSign _ _ bvEmb (fun y hy => ?_)
          (List.mem_map_of_mem hx) huw (himg.symm ▸ hu) (himg.symm ▸ hw) (himg.symm ▸ ha)
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hy
        exact (oFun_tri h.good h.uniq ht' 1).trans (by simp)
  lagrangian := ⊤
  maximal_isotropic := ⟨fun _ _ _ _ => rfl, fun _ _ _ => le_top⟩

end SData

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

section Checks

variable {N : ℕ}

def goodB (T : List (Fin N × Fin N × Fin N)) : Bool := T.all fun t => decide (triGood t)

lemma goodB_sound {T : List (Fin N × Fin N × Fin N)} (h : goodB T = true) :
    ∀ t ∈ T, triGood t := by
  simpa only [goodB, List.all_eq_true, decide_eq_true_eq] using h

def uniqB (T : List (Fin N × Fin N × Fin N)) : Bool :=
  T.all fun t => T.all fun t' =>
    !(decide (inTri t'.1 t) && decide (inTri t'.2.1 t) && decide (inTri t'.2.2 t)) ||
      decide (t' = t)

lemma uniqB_sound {T : List (Fin N × Fin N × Fin N)} (h : uniqB T = true) : triUniq T := by
  intro t ht t' ht' hr
  simp only [uniqB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h t ht t' ht' with (h1 | h1) | h1
  · rcases h1 with h1 | h1
    · exact absurd (hr 0) h1
    · exact absurd (hr 1) h1
  · exact absurd (hr 2) h1
  · exact h1

def cohB (T : List (Fin N × Fin N × Fin N)) : Bool :=
  T.all fun t => T.all fun t' => (List.finRange 3).all fun r => (List.finRange 3).all fun r' =>
    !(decide (tv t (r + 1) = tv t' (r' + 1)) && decide (tv t (r + 2) = tv t' (r' + 2))) ||
      decide (t = t')

lemma cohB_sound {T : List (Fin N × Fin N × Fin N)} (h : cohB T = true) : triCoh T := by
  intro t ht t' ht' r r' h1 h2
  simp only [cohB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h t ht t' ht' r (List.mem_finRange r) r' (List.mem_finRange r') with (h3 | h3) | h3
  · exact absurd h1 h3
  · exact absurd h2 h3
  · exact h3

def linkOpenB (T : List (Fin N × Fin N × Fin N)) (v : Fin N) (L : List (Fin N)) : Bool :=
  decide L.Nodup && (L.all fun x => decide (x ≠ v)) && decide (2 ≤ L.length) &&
  (T.all fun t => !decide (inTri v t) ||
    (List.range (L.length - 1)).any fun i =>
      decide (triHas t v (L.getD i v) (L.getD (i + 1) v))) &&
  ((List.range (L.length - 1)).all fun i => T.any fun t =>
    decide (triHas t v (L.getD i v) (L.getD (i + 1) v)))

lemma linkOpenB_sound {T : List (Fin N × Fin N × Fin N)} {v : Fin N} {L : List (Fin N)}
    (h : linkOpenB T v L = true) : linkOpen T v L := by
  simp only [linkOpenB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun hv => h2 v hv rfl, h3, fun t ht hvt => ?_, fun i hi => ?_⟩
  · rcases h4 t ht with h6 | ⟨i, hi, h6⟩
    · exact absurd hvt h6
    · exact ⟨i, hi, h6⟩
  · obtain ⟨t, ht, h6⟩ := h5 i hi
    exact ⟨t, ht, h6⟩

def linkClosedB (T : List (Fin N × Fin N × Fin N)) (v : Fin N) (L : List (Fin N)) : Bool :=
  decide L.Nodup && (L.all fun x => decide (x ≠ v)) && decide (3 ≤ L.length) &&
  (T.all fun t => !decide (inTri v t) ||
    (List.range L.length).any fun i =>
      decide (triHas t v (L.getD i v) (L.getD ((i + 1) % L.length) v))) &&
  ((List.range L.length).all fun i => T.any fun t =>
    decide (triHas t v (L.getD i v) (L.getD ((i + 1) % L.length) v)))

lemma linkClosedB_sound {T : List (Fin N × Fin N × Fin N)} {v : Fin N} {L : List (Fin N)}
    (h : linkClosedB T v L = true) : linkClosed T v L := by
  simp only [linkClosedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun hv => h2 v hv rfl, h3, fun t ht hvt => ?_, fun i hi => ?_⟩
  · rcases h4 t ht with h6 | ⟨i, hi, h6⟩
    · exact absurd hvt h6
    · exact ⟨i, hi, h6⟩
  · obtain ⟨t, ht, h6⟩ := h5 i hi
    exact ⟨t, ht, h6⟩

def linkB (T : List (Fin N × Fin N × Fin N)) (lk : Fin N → Bool × List (Fin N)) : Bool :=
  (List.finRange N).all fun v => !(T.any fun t => decide (inTri v t)) ||
    (if (lk v).1 then linkClosedB T v (lk v).2 else linkOpenB T v (lk v).2)

lemma linkB_sound {T : List (Fin N × Fin N × Fin N)} {lk : Fin N → Bool × List (Fin N)}
    (h : linkB T lk = true) : ∀ v, (∃ t ∈ T, inTri v t) →
      if (lk v).1 then linkClosed T v (lk v).2 else linkOpen T v (lk v).2 := by
  intro v hv
  simp only [linkB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false,
    decide_eq_true_eq] at h
  rcases h v (List.mem_finRange v) with h1 | h1
  · obtain ⟨t, ht, hvt⟩ := hv
    exact absurd hvt (h1 t ht)
  · by_cases hc : (lk v).1 = true
    · rw [if_pos hc] at h1 ⊢
      exact linkClosedB_sound h1
    · rw [if_neg hc] at h1 ⊢
      exact linkOpenB_sound h1

def bdryB {m : ℕ} (T : List (Fin N × Fin N × Fin N)) (cyc : Fin m → Fin 4 → Fin N) : Bool :=
  ((List.finRange m).all fun j => (List.finRange 4).all fun i => (List.finRange 4).all fun i' =>
    !decide (cyc j i = cyc j i') || decide (i = i')) &&
  ((List.finRange m).all fun j => (List.finRange m).all fun j' => (List.finRange 4).all fun i =>
    (List.finRange 4).all fun i' => !decide (cyc j i = cyc j' i') || decide (j = j')) &&
  ((List.finRange m).all fun j => (List.finRange 4).all fun i => T.any fun t =>
    (List.finRange 3).any fun r =>
      decide (tv t (r + 1) = cyc j i) && decide (tv t (r + 2) = cyc j (i + 1)) &&
        T.all fun t' => !(decide (inTri (cyc j i) t') && decide (inTri (cyc j (i + 1)) t')) ||
          decide (t' = t)) &&
  (T.all fun t => (List.finRange 3).all fun r =>
    ((List.finRange m).any fun j => (List.finRange 4).any fun i =>
      (decide (tv t (r + 1) = cyc j i) && decide (tv t (r + 2) = cyc j (i + 1))) ||
      (decide (tv t (r + 2) = cyc j i) && decide (tv t (r + 1) = cyc j (i + 1)))) ||
    (T.any fun t' => decide (t' ≠ t) && decide (inTri (tv t (r + 1)) t') &&
      decide (inTri (tv t (r + 2)) t')))

lemma bdryB_sound {m : ℕ} {T : List (Fin N × Fin N × Fin N)} {cyc : Fin m → Fin 4 → Fin N}
    (h : bdryB T cyc = true) : BdryOK T cyc := by
  simp only [bdryB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.mem_finRange, true_and,
    Bool.and_eq_false_iff, forall_const] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun j i i' hii => ?_, fun j j' i i' hjj => ?_, fun j i => ?_, fun t ht r => ?_⟩
  · rcases h1 j i i' with h5 | h5
    · exact absurd hii h5
    · exact h5
  · rcases h2 j j' i i' with h5 | h5
    · exact absurd hjj h5
    · exact h5
  · obtain ⟨t, ht, r, ⟨h5, h6⟩, h7⟩ := h3 j i
    refine ⟨t, ht, r, h5, h6, fun t' ht' ha hb => ?_⟩
    rcases h7 t' ht' with (h8 | h8) | h8
    · exact absurd ha h8
    · exact absurd hb h8
    · exact h8
  · rcases h4 t ht r with ⟨j, i, h5 | h5⟩ | ⟨t', ht', ⟨h5, h6⟩, h7⟩
    · exact Or.inl ⟨j, i, Or.inl h5⟩
    · exact Or.inl ⟨j, i, Or.inr h5⟩
    · exact Or.inr ⟨t', ht', h5, h6, h7⟩

def SData.validB {m : ℕ} (D : SData N (Fin m)) : Bool :=
  goodB D.tris && uniqB D.tris && cohB D.tris && linkB D.tris D.lk && bdryB D.tris D.cyc

theorem SData.valid_of_validB {m : ℕ} {D : SData N (Fin m)} (h : D.validB = true)
    {U V : List (ℕ × ℕ × ℕ × ℤ)} (hc : PLIntersection.IsCrossingTable (D.tris.map triSet)
      (PLIntersection.listSign (D.tris.map tv)) U V) : D.Valid := by
  simp only [SData.validB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨goodB_sound h1, uniqB_sound h2, cohB_sound h3, linkB_sound h4, bdryB_sound h5, U, V, hc⟩

end Checks

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section CircleMap

def aC (ξ : Fin 3 →₀ ℝ) : ℝ := ξ 0 - (ξ 1 + ξ 2) / 2 - min (ξ 1) (ξ 2)

lemma aC_bounds {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) : -1 ≤ aC ξ ∧ aC ξ ≤ 1 := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, -⟩ := hξ
  have hm0 : 0 ≤ min (ξ 1) (ξ 2) := le_min h1 h2
  have hm1 : min (ξ 1) (ξ 2) ≤ ξ 1 := min_le_left _ _
  have hm2 : min (ξ 1) (ξ 2) ≤ ξ 2 := min_le_right _ _
  unfold aC
  constructor <;> linarith

lemma aC_sq_le {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) : aC ξ ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := aC_bounds hξ
  nlinarith

def circIm (ξ : Fin 3 →₀ ℝ) : ℝ :=
  if ξ 2 ≤ ξ 1 then Real.sqrt (1 - aC ξ ^ 2) else -Real.sqrt (1 - aC ξ ^ 2)

lemma circ_sq {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) : aC ξ ^ 2 + circIm ξ ^ 2 = 1 := by
  have h := Real.sq_sqrt (sub_nonneg.2 (aC_sq_le hξ))
  unfold circIm
  split_ifs
  · rw [h]; ring
  · rw [neg_sq, h]; ring

lemma mem_circle_of_sq {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    (⟨u, v⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
    Complex.norm_eq_sqrt_sq_add_sq]
  simp [h]

def circFun (ξ : stdPLCircle) : Circle :=
  ⟨⟨aC ξ, circIm ξ⟩, mem_circle_of_sq (circ_sq (circ_mem_B2 ξ))⟩

def upperPt (u : ℝ) : Fin 3 →₀ ℝ :=
  if -1 / 2 ≤ u then mk3 ((2 * u + 1) / 3) ((2 - 2 * u) / 3) 0
  else mk3 0 ((3 + 2 * u) / 2) (-(2 * u + 1) / 2)

def swap12 (ξ : Fin 3 →₀ ℝ) : Fin 3 →₀ ℝ := mk3 (ξ 0) (ξ 2) (ξ 1)

lemma upperPt_mem {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : upperPt u ∈ B2 := by
  unfold upperPt
  split_ifs with h
  · exact mk3_mem_B2 (by linarith) (by linarith) le_rfl (by ring) (Or.inr (Or.inr rfl))
  · push Not at h
    exact mk3_mem_B2 le_rfl (by linarith) (by linarith) (by ring) (Or.inl rfl)

lemma upperPt_le {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : (upperPt u) 2 ≤ (upperPt u) 1 := by
  unfold upperPt
  split_ifs with h
  · simp only [mk3_one, mk3_two]; linarith
  · simp only [mk3_one, mk3_two]; linarith

lemma aC_upperPt {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : aC (upperPt u) = u := by
  unfold upperPt aC
  split_ifs with h
  · simp only [mk3_zero, mk3_one, mk3_two]
    rw [min_eq_right (by linarith)]
    ring
  · push Not at h
    simp only [mk3_zero, mk3_one, mk3_two]
    rw [min_eq_right (by linarith)]
    ring

lemma eq_mk3 (ξ : Fin 3 →₀ ℝ) : ξ = mk3 (ξ 0) (ξ 1) (ξ 2) := by
  ext k
  fin_cases k <;> simp

lemma upperPt_aC {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) (h : ξ 2 ≤ ξ 1) : upperPt (aC ξ) = ξ := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  have ha : aC ξ = ξ 0 - (ξ 1 + ξ 2) / 2 - ξ 2 := by unfold aC; rw [min_eq_right h]
  conv_rhs => rw [eq_mk3 ξ]
  unfold upperPt
  rcases hz with hz | hz | hz
  ·
    by_cases h5 : -1 / 2 ≤ aC ξ
    · rw [if_pos h5]
      have : ξ 2 = 0 := by rw [ha] at h5; linarith
      rw [ha, hz, this]
      congr 1 <;> linarith
    · rw [if_neg h5, ha, hz]
      congr 1 <;> linarith
  ·
    have h6 : ξ 2 = 0 := by linarith
    rw [if_pos (by rw [ha]; linarith), ha, hz, h6]
    congr 1 <;> linarith
  · rw [if_pos (by rw [ha]; linarith), ha, hz]
    congr 1 <;> linarith

lemma swap12_mem {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) : swap12 ξ ∈ B2 := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  exact mk3_mem_B2 h0 h2 h1 (by linarith) (by tauto)

lemma aC_swap12 (ξ : Fin 3 →₀ ℝ) : aC (swap12 ξ) = aC ξ := by
  unfold aC swap12
  simp only [mk3_zero, mk3_one, mk3_two]
  rw [min_comm, add_comm (ξ 2)]

lemma swap12_swap12 (ξ : Fin 3 →₀ ℝ) : swap12 (swap12 ξ) = ξ := by
  conv_rhs => rw [eq_mk3 ξ]
  simp only [swap12, mk3_zero, mk3_one, mk3_two]

lemma aC_sq_lt {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) (h : ξ 1 < ξ 2) : aC ξ ^ 2 < 1 := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  have ha : aC ξ = ξ 0 - (ξ 1 + ξ 2) / 2 - ξ 1 := by unfold aC; rw [min_eq_left h.le]
  have hlt : aC ξ < 1 := by rw [ha]; linarith
  have hgt : -1 < aC ξ := by rw [ha]; linarith
  nlinarith

lemma aC_sq_eq {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) (h : ξ 1 = ξ 2) : aC ξ ^ 2 = 1 := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  have ha : aC ξ = ξ 0 - (ξ 1 + ξ 2) / 2 - ξ 1 := by unfold aC; rw [min_eq_left h.le]
  rcases hz with hz | hz | hz
  · have : aC ξ = -1 := by rw [ha]; linarith
    rw [this]; norm_num
  · have : aC ξ = 1 := by rw [ha]; linarith
    rw [this]; norm_num
  · have : aC ξ = 1 := by rw [ha]; linarith
    rw [this]; norm_num

lemma circle_re_bounds (w : Circle) : -1 ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 := by
  have h := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h
  constructor <;> nlinarith [mul_self_nonneg (w : ℂ).im]

def circInvPt (w : ℂ) : Fin 3 →₀ ℝ :=
  if 0 ≤ w.im then upperPt w.re else swap12 (upperPt w.re)

lemma circInvPt_mem (w : Circle) : circInvPt (w : ℂ) ∈ (stdSimplexBoundary 2).space := by
  rw [stdSimplexBoundary2_space]
  obtain ⟨h1, h2⟩ := circle_re_bounds w
  unfold circInvPt
  split_ifs
  · exact upperPt_mem h1 h2
  · exact swap12_mem (upperPt_mem h1 h2)

def circEquiv : stdPLCircle ≃ Circle where
  toFun := circFun
  invFun w := ⟨circInvPt (w : ℂ), circInvPt_mem w⟩
  left_inv ξ := by
    apply Subtype.ext
    have hξ := circ_mem_B2 ξ
    show circInvPt (⟨aC ξ, circIm ξ⟩ : ℂ) = ξ
    unfold circInvPt
    by_cases h : (ξ : Fin 3 →₀ ℝ) 2 ≤ (ξ : Fin 3 →₀ ℝ) 1
    · have him : 0 ≤ circIm (ξ : Fin 3 →₀ ℝ) := by
        unfold circIm; rw [if_pos h]; exact Real.sqrt_nonneg _
      rw [if_pos him]
      exact upperPt_aC hξ h
    · push Not at h
      have him : ¬ 0 ≤ circIm (ξ : Fin 3 →₀ ℝ) := by
        unfold circIm
        rw [if_neg (not_le.2 h), not_le, neg_lt_zero]
        exact Real.sqrt_pos.2 (sub_pos.2 (aC_sq_lt hξ h))
      rw [if_neg him]
      show swap12 (upperPt (aC (ξ : Fin 3 →₀ ℝ))) = ξ
      rw [← aC_swap12, upperPt_aC (swap12_mem hξ) (by simp only [swap12, mk3_one, mk3_two]; exact h.le),
        swap12_swap12]
  right_inv w := by
    apply Circle.ext
    obtain ⟨h1, h2⟩ := circle_re_bounds w
    have hn := Circle.normSq_coe w
    rw [Complex.normSq_apply] at hn
    have hsq : 1 - (w : ℂ).re ^ 2 = (w : ℂ).im ^ 2 := by nlinarith
    show (⟨aC (circInvPt (w : ℂ)), circIm (circInvPt (w : ℂ))⟩ : ℂ) = w
    apply Complex.ext
    · show aC (circInvPt (w : ℂ)) = (w : ℂ).re
      unfold circInvPt
      split_ifs
      · exact aC_upperPt h1 h2
      · rw [aC_swap12]; exact aC_upperPt h1 h2
    · show circIm (circInvPt (w : ℂ)) = (w : ℂ).im
      unfold circInvPt
      by_cases hv : 0 ≤ (w : ℂ).im
      · rw [if_pos hv]
        unfold circIm
        rw [if_pos (upperPt_le h1 h2), aC_upperPt h1 h2, hsq, Real.sqrt_sq hv]
      · rw [if_neg hv]
        push Not at hv
        unfold circIm
        rw [aC_swap12, aC_upperPt h1 h2, hsq]
        have hsqrt : Real.sqrt ((w : ℂ).im ^ 2) = -(w : ℂ).im := by
          rw [← neg_sq, Real.sqrt_sq (by linarith)]
        by_cases hle : (swap12 (upperPt (w : ℂ).re)) 2 ≤ (swap12 (upperPt (w : ℂ).re)) 1
        · exfalso
          simp only [swap12, mk3_one, mk3_two] at hle
          have heq := aC_sq_eq (upperPt_mem h1 h2) (le_antisymm hle (upperPt_le h1 h2))
          rw [aC_upperPt h1 h2] at heq
          nlinarith
        · rw [if_neg hle, hsqrt, neg_neg]

lemma circIm_swap12 {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) : circIm (swap12 ξ) = -circIm ξ := by
  unfold circIm
  rw [aC_swap12]
  simp only [swap12, mk3_one, mk3_two]
  rcases lt_trichotomy (ξ 1) (ξ 2) with h | h | h
  · rw [if_pos h.le, if_neg (not_le.2 h), neg_neg]
  · rw [if_pos h.le, if_pos h.ge, aC_sq_eq hξ h, sub_self, Real.sqrt_zero, neg_zero]
  · rw [if_neg (not_le.2 h), if_pos h.le]

lemma reflect_coe (t : stdPLCircle) :
    (stdPLCircle.reflect t : Fin 3 →₀ ℝ) = swap12 (t : Fin 3 →₀ ℝ) := by
  have h : ∀ k : Fin 3, (stdPLCircle.reflect t : Fin 3 →₀ ℝ) k =
      (t : Fin 3 →₀ ℝ) (Equiv.swap 1 2 k) := by
    intro k
    show (stdPLCircle.reflectLinear (t : Fin 3 →₀ ℝ)) k = _
    rw [stdPLCircle.reflectLinear_apply, Finsupp.equivMapDomain_apply]
    rfl
  rw [eq_mk3 (stdPLCircle.reflect t : Fin 3 →₀ ℝ), h 0, h 1, h 2]
  rfl

lemma circEquiv_reflect (t : stdPLCircle) :
    (circEquiv (stdPLCircle.reflect t) : ℂ) = conj (circEquiv t : ℂ) := by
  show (⟨aC (stdPLCircle.reflect t : Fin 3 →₀ ℝ), circIm (stdPLCircle.reflect t : Fin 3 →₀ ℝ)⟩ : ℂ) =
    conj (⟨aC (t : Fin 3 →₀ ℝ), circIm (t : Fin 3 →₀ ℝ)⟩ : ℂ)
  rw [reflect_coe, aC_swap12, circIm_swap12 (circ_mem_B2 t)]
  apply Complex.ext
  · simp
  · simp

lemma sqrt_three_quarters : Real.sqrt (1 - (-1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith

lemma circEquiv_vertex (x : stdPLCircle) (k : Fin (2 + 1))
    (hx : (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1) :
    circEquiv x = Circle.exp (2 * Real.pi * (k : ℕ) / 3) := by
  obtain ⟨s0, s1, s2⟩ := single_eq_mk3
  apply Circle.ext
  rw [Circle.coe_exp]
  show (⟨aC (x : Fin 3 →₀ ℝ), circIm (x : Fin 3 →₀ ℝ)⟩ : ℂ) = _
  have hk3 : ∀ j : Fin (2 + 1), j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hk3 k with rfl | rfl | rfl
  · have hx' : (x : Fin 3 →₀ ℝ) = mk3 1 0 0 := hx.trans s0
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp [hx', aC]
    · rw [Complex.exp_ofReal_mul_I_im]
      simp [hx', aC, circIm]
  · have hx' : (x : Fin 3 →₀ ℝ) = mk3 0 1 0 := hx.trans s1
    have ha : aC (x : Fin 3 →₀ ℝ) = -1 / 2 := by
      simp only [hx', aC, mk3_zero, mk3_one, mk3_two]; norm_num
    have hang : (2 * Real.pi * ((1 : Fin (2 + 1)) : ℕ) / 3 : ℝ) = Real.pi - Real.pi / 3 := by
      norm_num; ring
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, hang, Real.cos_pi_sub, Real.cos_pi_div_three]
      show aC (x : Fin 3 →₀ ℝ) = _
      rw [ha]; norm_num
    · rw [Complex.exp_ofReal_mul_I_im, hang, Real.sin_pi_sub, Real.sin_pi_div_three]
      show circIm (x : Fin 3 →₀ ℝ) = _
      unfold circIm
      rw [ha, if_pos (by simp [hx']), sqrt_three_quarters]
  · have hx' : (x : Fin 3 →₀ ℝ) = mk3 0 0 1 := hx.trans s2
    have ha : aC (x : Fin 3 →₀ ℝ) = -1 / 2 := by
      simp only [hx', aC, mk3_zero, mk3_one, mk3_two]; norm_num
    have hang : (2 * Real.pi * ((2 : Fin (2 + 1)) : ℕ) / 3 : ℝ) = Real.pi / 3 + Real.pi := by
      norm_num; ring
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, hang, Real.cos_add_pi, Real.cos_pi_div_three]
      show aC (x : Fin 3 →₀ ℝ) = _
      rw [ha]; norm_num
    · rw [Complex.exp_ofReal_mul_I_im, hang, Real.sin_add_pi, Real.sin_pi_div_three]
      show circIm (x : Fin 3 →₀ ℝ) = _
      unfold circIm
      rw [ha, if_neg (by simp [hx']), sqrt_three_quarters]

end CircleMap

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section ModelFns

def gU (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

def gT (x : ℝ) : ℝ := min (2 * (1 + x)) (2 / 3 * (1 - x))

def fH (h : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (max 0 (h x))

def rho (h : ℝ → ℝ) (x : ℝ) : ℝ := (gU x - fH h x) / gT x

structure HoleFn (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  left : h (-1) ≤ 0
  right : h 1 ≤ 0
  lt : ∀ x, -1 < x → x < 1 → h x < 1 - x ^ 2

lemma gU_nonneg (x : ℝ) : 0 ≤ gU x := Real.sqrt_nonneg _

lemma fH_nonneg (h : ℝ → ℝ) (x : ℝ) : 0 ≤ fH h x := Real.sqrt_nonneg _

lemma fH_eq_zero {h : ℝ → ℝ} {x : ℝ} : fH h x = 0 ↔ h x ≤ 0 := by
  rw [fH, Real.sqrt_eq_zero', max_le_iff]
  exact ⟨fun hh => hh.2, fun hh => ⟨le_rfl, hh⟩⟩

lemma continuous_gU : Continuous gU := by unfold gU; fun_prop

lemma continuous_gT : Continuous gT := by unfold gT; fun_prop

lemma continuous_fH {h : ℝ → ℝ} (hh : Continuous h) : Continuous (fH h) := by
  unfold fH; fun_prop

lemma gT_pos {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : 0 < gT x :=
  lt_min (by linarith) (by linarith)

lemma gT_nonneg {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ gT x :=
  le_min (by linarith) (by linarith)

lemma gT_le_one (x : ℝ) : gT x ≤ 1 := by
  unfold gT
  rcases le_total x (-1 / 2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma gT_eq_one {x : ℝ} (h : gT x = 1) : x = -1 / 2 := by
  have h1 : gT x ≤ 2 * (1 + x) := min_le_left _ _
  have h2 : gT x ≤ 2 / 3 * (1 - x) := min_le_right _ _
  rw [h] at h1 h2
  linarith

lemma gT_eq_zero {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (h : gT x = 0) : x = -1 ∨ x = 1 := by
  by_contra hcon
  push Not at hcon
  have := gT_pos (lt_of_le_of_ne h1 (Ne.symm hcon.1)) (lt_of_le_of_ne h2 hcon.2)
  linarith

lemma gU_end {x : ℝ} (h : x = -1 ∨ x = 1) : gU x = 0 := by
  rcases h with rfl | rfl <;> simp [gU]

lemma fH_end {h : ℝ → ℝ} (hh : HoleFn h) {x : ℝ} (hx : x = -1 ∨ x = 1) : fH h x = 0 := by
  rcases hx with rfl | rfl
  · exact fH_eq_zero.2 hh.left
  · exact fH_eq_zero.2 hh.right

lemma fH_lt_gU {h : ℝ → ℝ} (hh : HoleFn h) {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : fH h x < gU x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  exact Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt hpos (hh.lt x h1 h2))

lemma fH_le_gU {h : ℝ → ℝ} (hh : HoleFn h) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : fH h x ≤ gU x := by
  rcases eq_or_lt_of_le h1 with e | h1'
  · rw [fH_end hh (Or.inl e.symm), gU_end (Or.inl e.symm)]
  · rcases eq_or_lt_of_le h2 with e | h2'
    · rw [fH_end hh (Or.inr e), gU_end (Or.inr e)]
    · exact (fH_lt_gU hh h1' h2').le

lemma rho_pos {h : ℝ → ℝ} (hh : HoleFn h) {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : 0 < rho h x :=
  div_pos (sub_pos.2 (fH_lt_gU hh h1 h2)) (gT_pos h1 h2)

lemma rho_nonneg {h : ℝ → ℝ} (hh : HoleFn h) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ rho h x :=
  div_nonneg (sub_nonneg.2 (fH_le_gU hh h1 h2)) (gT_nonneg h1 h2)

lemma mul_rho_le {h : ℝ → ℝ} (hh : HoleFn h) {x γ : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1)
    (hγ : γ ≤ gT x) : γ * rho h x ≤ gU x - fH h x := by
  have hd : 0 ≤ gU x - fH h x := sub_nonneg.2 (fH_le_gU hh h1 h2)
  rcases eq_or_lt_of_le (gT_nonneg h1 h2) with e | hpos
  · rw [rho, ← e, div_zero, mul_zero]; exact hd
  · rw [rho, mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [hγ, hd]

end ModelFns

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section Sheet

variable {N : ℕ}

def xfL (X : Fin N → ℝ) : EN N →ₗ[ℝ] ℝ := ∑ v, X v • coordL v

lemma xfL_bv (X : Fin N → ℝ) (v : Fin N) : xfL X (bv v) = X v := by
  simp [xfL, bv_apply]

lemma continuous_xfL (X : Fin N → ℝ) : Continuous (xfL X) :=
  LinearMap.continuous_of_finiteDimensional _

lemma continuous_coord (v : Fin N) : Continuous (fun y : EN N => y v) :=
  LinearMap.continuous_of_finiteDimensional (coordL v)

lemma hullSet_triple {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {y : EN N}
    (hy : y ∈ hullSet {a, b, c}) :
    y = y a • bv a + y b • bv b + y c • bv c ∧ y a + y b + y c = 1 ∧ 0 ≤ y a ∧ 0 ≤ y b ∧
      0 ≤ y c := by
  obtain ⟨h1, h2, h3⟩ := hy
  have ha : a ∉ ({b, c} : Finset (Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩
  have hsum : ∑ i, y i = y a + y b + y c := by
    rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) (fun i _ hi => h3 i hi),
      Finset.sum_insert ha, Finset.sum_pair hbc, add_assoc]
  refine ⟨?_, by rw [← hsum]; exact h2, h1 a, h1 b, h1 c⟩
  conv_lhs => rw [← sum_smul_bv y]
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})
    (fun i _ hi => by rw [h3 i hi, zero_smul]), Finset.sum_insert ha, Finset.sum_pair hbc,
    add_assoc]

def Fan (c : Fin N) {m : ℕ} (u : Fin (m + 1) → Fin N) : Set (EN N) :=
  {y | ∃ i : Fin m, y ∈ hullSet {c, u i.castSucc, u i.succ}}

structure SheetOK (X : Fin N → ℝ) (c : Fin N) {m : ℕ} (u : Fin (m + 1) → Fin N) : Prop where
  apex : X c = -1 / 2
  mono : StrictMono (fun k => X (u k))
  left : X (u 0) = -1
  right : X (u (Fin.last m)) = 1
  ne : ∀ k, u k ≠ c

variable {X : Fin N → ℝ} {c : Fin N} {m : ℕ} {u : Fin (m + 1) → Fin N}

lemma SheetOK.inj (hS : SheetOK X c u) : Function.Injective u :=
  fun _ _ h => hS.mono.injective (congrArg X h)

lemma SheetOK.lb (hS : SheetOK X c u) (k : Fin (m + 1)) : -1 ≤ X (u k) := by
  rw [← hS.left]; exact hS.mono.monotone (Fin.zero_le k)

lemma SheetOK.ub (hS : SheetOK X c u) (k : Fin (m + 1)) : X (u k) ≤ 1 := by
  rw [← hS.right]; exact hS.mono.monotone (Fin.le_last k)

lemma SheetOK.step (hS : SheetOK X c u) (i : Fin m) : X (u i.castSucc) < X (u i.succ) :=
  hS.mono Fin.castSucc_lt_succ

lemma fan_pt (hS : SheetOK X c u) (i : Fin m) {y : EN N}
    (hy : y ∈ hullSet {c, u i.castSucc, u i.succ}) :
    y = y c • bv c + y (u i.castSucc) • bv (u i.castSucc) + y (u i.succ) • bv (u i.succ) ∧
    y c + y (u i.castSucc) + y (u i.succ) = 1 ∧ 0 ≤ y c ∧ 0 ≤ y (u i.castSucc) ∧
    0 ≤ y (u i.succ) ∧
    xfL X y = -(y c) / 2 + y (u i.castSucc) * X (u i.castSucc) + y (u i.succ) * X (u i.succ) := by
  have hne : u i.castSucc ≠ u i.succ := fun h => (Fin.castSucc_lt_succ).ne (hS.inj h)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hullSet_triple (hS.ne _).symm (hS.ne _).symm hne hy
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have h6 := congrArg (xfL X) h1
  rw [map_add, map_add, map_smul, map_smul, map_smul, xfL_bv, xfL_bv, xfL_bv, hS.apex] at h6
  rw [h6]
  simp only [smul_eq_mul]
  ring

lemma fan_bounds (hS : SheetOK X c u) {y : EN N} (hy : y ∈ Fan c u) :
    0 ≤ y c ∧ y c ≤ gT (xfL X y) ∧ -1 ≤ xfL X y ∧ xfL X y ≤ 1 := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := fan_pt hS i hi
  have a1 := hS.lb i.castSucc
  have a2 := hS.ub i.castSucc
  have b1 := hS.lb i.succ
  have b2 := hS.ub i.succ
  have p1 : 0 ≤ y (u i.castSucc) * (X (u i.castSucc) + 1) := mul_nonneg h4 (by linarith)
  have p2 : 0 ≤ y (u i.succ) * (X (u i.succ) + 1) := mul_nonneg h5 (by linarith)
  have p3 : 0 ≤ y (u i.castSucc) * (1 - X (u i.castSucc)) := mul_nonneg h4 (by linarith)
  have p4 : 0 ≤ y (u i.succ) * (1 - X (u i.succ)) := mul_nonneg h5 (by linarith)
  refine ⟨h3, le_min ?_ ?_, ?_, ?_⟩ <;> rw [h6] <;> nlinarith

lemma fan_base_same (hS : SheetOK X c u) (i : Fin m) {y y' : EN N}
    (hy : y ∈ hullSet {c, u i.castSucc, u i.succ}) (hy' : y' ∈ hullSet {c, u i.castSucc, u i.succ})
    (hc : y c = y' c) (hx : xfL X y = xfL X y') : y = y' := by
  obtain ⟨h1, h2, -, -, -, h6⟩ := fan_pt hS i hy
  obtain ⟨h1', h2', -, -, -, h6'⟩ := fan_pt hS i hy'
  have hstep := hS.step i
  have E1 : y (u i.castSucc) * X (u i.castSucc) + y (u i.succ) * X (u i.succ) =
      y' (u i.castSucc) * X (u i.castSucc) + y' (u i.succ) * X (u i.succ) := by linarith
  have E2 : y (u i.castSucc) + y (u i.succ) = y' (u i.castSucc) + y' (u i.succ) := by linarith
  have e1 : y (u i.castSucc) = y' (u i.castSucc) := by
    have : (y (u i.castSucc) - y' (u i.castSucc)) * (X (u i.castSucc) - X (u i.succ)) = 0 := by
      linear_combination E1 - X (u i.succ) * E2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have e2 : y (u i.succ) = y' (u i.succ) := by linarith
  rw [h1, h1', hc, e1, e2]

lemma fan_base_lt (hS : SheetOK X c u) {i j : Fin m} (hij : i < j) {y y' : EN N}
    (hy : y ∈ hullSet {c, u i.castSucc, u i.succ}) (hy' : y' ∈ hullSet {c, u j.castSucc, u j.succ})
    (hc : y c = y' c) (hx : xfL X y = xfL X y') : y = y' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fan_pt hS i hy
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := fan_pt hS j hy'
  have hstep := hS.step i
  have hstep' := hS.step j
  have hmid : X (u i.succ) ≤ X (u j.castSucc) :=
    hS.mono.monotone (by rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  have E1 : y (u i.castSucc) * X (u i.castSucc) + y (u i.succ) * X (u i.succ) =
      y' (u j.castSucc) * X (u j.castSucc) + y' (u j.succ) * X (u j.succ) := by linarith
  have E2 : y (u i.castSucc) + y (u i.succ) = y' (u j.castSucc) + y' (u j.succ) := by linarith
  have p1 : 0 ≤ y (u i.castSucc) * (X (u i.succ) - X (u i.castSucc)) :=
    mul_nonneg h4 (by linarith)
  have p2 : 0 ≤ y' (u j.succ) * (X (u j.succ) - X (u j.castSucc)) :=
    mul_nonneg h5' (by linarith)
  have p3 : 0 ≤ (y' (u j.castSucc) + y' (u j.succ)) * (X (u j.castSucc) - X (u i.succ)) :=
    mul_nonneg (by linarith) (by linarith)
  have key : y (u i.castSucc) * (X (u i.succ) - X (u i.castSucc)) +
      y' (u j.succ) * (X (u j.succ) - X (u j.castSucc)) +
      (y' (u j.castSucc) + y' (u j.succ)) * (X (u j.castSucc) - X (u i.succ)) = 0 := by
    linear_combination (-1 : ℝ) * E1 + X (u i.succ) * E2
  have hA : y (u i.castSucc) * (X (u i.succ) - X (u i.castSucc)) = 0 := by linarith
  have hB : y' (u j.succ) * (X (u j.succ) - X (u j.castSucc)) = 0 := by linarith
  have hC : (y' (u j.castSucc) + y' (u j.succ)) * (X (u j.castSucc) - X (u i.succ)) = 0 := by
    linarith
  have e1 : y (u i.castSucc) = 0 := by
    rcases mul_eq_zero.1 hA with h | h
    · exact h
    · linarith
  have e2 : y' (u j.succ) = 0 := by
    rcases mul_eq_zero.1 hB with h | h
    · exact h
    · linarith
  rcases mul_eq_zero.1 hC with h | h
  ·
    have e3 : y' (u j.castSucc) = 0 := by linarith
    have e4 : y (u i.succ) = 0 := by linarith
    rw [h1, h1', hc, e1, e2, e3, e4]
    simp only [zero_smul, add_zero]
  · have e5' : j.castSucc = i.succ :=
      hS.mono.injective (show X (u j.castSucc) = X (u i.succ) by linarith)
    have e5 : u j.castSucc = u i.succ := congrArg u e5'
    have e6 : y' (u j.castSucc) = y (u i.succ) := by linarith
    rw [h1, h1', hc, e1, e2, e6, e5]
    simp only [zero_smul, add_zero]

lemma fan_base (hS : SheetOK X c u) {y y' : EN N} (hy : y ∈ Fan c u) (hy' : y' ∈ Fan c u)
    (hc : y c = y' c) (hx : xfL X y = xfL X y') : y = y' := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := hy'
  rcases lt_trichotomy i j with h | h | h
  · exact fan_base_lt hS h hi hj hc hx
  · subst h; exact fan_base_same hS i hi hj hc hx
  · exact (fan_base_lt hS h hj hi hc.symm hx.symm).symm

lemma gT_end {x : ℝ} (h : x = -1 ∨ x = 1) : gT x = 0 := by
  rcases h with rfl | rfl <;> norm_num [gT]

def PhiS (X : Fin N → ℝ) (h : ℝ → ℝ) (c : Fin N) (y : EN N) : ℂ :=
  ⟨xfL X y, fH h (xfL X y) + y c * rho h (xfL X y)⟩

variable {h : ℝ → ℝ}

lemma PhiS_injOn (hS : SheetOK X c u) (hh : HoleFn h) : InjOn (PhiS X h c) (Fan c u) := by
  intro y hy y' hy' heq
  have hx : xfL X y = xfL X y' := congrArg Complex.re heq
  have him : fH h (xfL X y) + y c * rho h (xfL X y) = fH h (xfL X y') + y' c * rho h (xfL X y') :=
    congrArg Complex.im heq
  obtain ⟨b1, b2, b3, b4⟩ := fan_bounds hS hy
  obtain ⟨b1', b2', -, -⟩ := fan_bounds hS hy'
  rw [← hx] at him b2'
  have hc : y c = y' c := by
    by_cases hρ : rho h (xfL X y) = 0
    · have hend : xfL X y = -1 ∨ xfL X y = 1 := by
        by_contra hcon
        push Not at hcon
        exact (rho_pos hh (lt_of_le_of_ne b3 (Ne.symm hcon.1)) (lt_of_le_of_ne b4 hcon.2)).ne' hρ
      rw [gT_end hend] at b2 b2'
      linarith
    · have : (y c - y' c) * rho h (xfL X y) = 0 := by linarith
      rcases mul_eq_zero.1 this with h5 | h5
      · linarith
      · exact absurd h5 hρ
  exact fan_base hS hy hy' hc hx

lemma PhiS_mem (hS : SheetOK X c u) (hh : HoleFn h) {y : EN N} (hy : y ∈ Fan c u) :
    -1 ≤ (PhiS X h c y).re ∧ (PhiS X h c y).re ≤ 1 ∧
      fH h (PhiS X h c y).re ≤ (PhiS X h c y).im ∧ (PhiS X h c y).im ≤ gU (PhiS X h c y).re := by
  obtain ⟨b1, b2, b3, b4⟩ := fan_bounds hS hy
  refine ⟨b3, b4, ?_, ?_⟩
  · show fH h (xfL X y) ≤ fH h (xfL X y) + y c * rho h (xfL X y)
    have := mul_nonneg b1 (rho_nonneg hh b3 b4)
    linarith
  · show fH h (xfL X y) + y c * rho h (xfL X y) ≤ gU (xfL X y)
    have := mul_rho_le hh b3 b4 b2
    linarith

lemma SheetOK.pos (hS : SheetOK X c u) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have h1 := hS.left
    have h2 := hS.right
    rw [show (Fin.last 0 : Fin (0 + 1)) = 0 from rfl] at h2
    linarith
  · exact h0

lemma path_find (hS : SheetOK X c u) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    ∃ i : Fin m, X (u i.castSucc) ≤ t ∧ t ≤ X (u i.succ) := by
  classical
  have hm := hS.pos
  have hne : (Finset.univ.filter (fun i : Fin m => X (u i.castSucc) ≤ t)).Nonempty :=
    ⟨⟨0, hm⟩, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
      rw [this, hS.left]; exact ht1⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun i : Fin m => i.val) hne
  rw [Finset.mem_filter] at hi
  refine ⟨i, hi.2, ?_⟩
  by_contra hcon
  push Not at hcon
  by_cases hlast : i.val + 1 < m
  · have hmem : (⟨i.val + 1, hlast⟩ : Fin m) ∈ Finset.univ.filter
        (fun i : Fin m => X (u i.castSucc) ≤ t) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : (⟨i.val + 1, hlast⟩ : Fin m).castSucc = i.succ := rfl
      rw [this]; exact hcon.le
    have := hmax _ hmem
    simp only at this
    omega
  · have : i.succ = Fin.last m := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
    rw [this, hS.right] at hcon
    linarith

lemma PhiS_surj (hS : SheetOK X c u) (hh : HoleFn h) {z : ℂ} (h1 : -1 ≤ z.re) (h2 : z.re ≤ 1)
    (h3 : fH h z.re ≤ z.im) (h4 : z.im ≤ gU z.re) : ∃ y ∈ Fan c u, PhiS X h c y = z := by
  have hm := hS.pos
  by_cases hend : z.re = -1 ∨ z.re = 1
  ·
    have hY : z.im = 0 := by
      rw [gU_end hend] at h4; rw [fH_end hh hend] at h3; linarith
    have hk : ∃ k : Fin (m + 1), X (u k) = z.re ∧ bv (u k) ∈ Fan c u := by
      rcases hend with he | he
      · refine ⟨0, by rw [hS.left, he], ⟨0, hm⟩, bv_mem_hullSet ?_⟩
        have : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
        rw [this]; simp
      · refine ⟨Fin.last m, by rw [hS.right, he], ⟨m - 1, by omega⟩, bv_mem_hullSet ?_⟩
        have : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        rw [this]; simp
    obtain ⟨k, hk1, hk2⟩ := hk
    refine ⟨bv (u k), hk2, ?_⟩
    apply Complex.ext
    · show xfL X (bv (u k)) = z.re
      rw [xfL_bv, hk1]
    · show fH h (xfL X (bv (u k))) + (bv (u k) : EN N) c * rho h (xfL X (bv (u k))) = z.im
      rw [xfL_bv, hk1, fH_end hh hend, bv_apply, if_neg (hS.ne k).symm, zero_mul, hY, add_zero]
  · push Not at hend
    have h1' : -1 < z.re := lt_of_le_of_ne h1 (Ne.symm hend.1)
    have h2' : z.re < 1 := lt_of_le_of_ne h2 hend.2
    have hd : 0 < gU z.re - fH h z.re := sub_pos.2 (fH_lt_gU hh h1' h2')
    have hgt := gT_pos h1' h2'
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (z.im - fH h z.re) / (gU z.re - fH h z.re) := ⟨_, rfl⟩
    have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith) hd.le
    have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hd]; linarith
    have hlamd : lam * (gU z.re - fH h z.re) = z.im - fH h z.re := by
      rw [hlam]; exact div_mul_cancel₀ _ hd.ne'
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = lam * gT z.re := ⟨_, rfl⟩
    have hγ0 : 0 ≤ γ := by rw [hγ]; exact mul_nonneg hlam0 hgt.le
    have hγg : γ ≤ gT z.re := by rw [hγ]; nlinarith
    have hγ1 : γ ≤ 1 := hγg.trans (gT_le_one _)
    have hγρ : γ * rho h z.re = z.im - fH h z.re := by
      rw [hγ, rho, mul_assoc, mul_div_cancel₀ _ hgt.ne', hlamd]
    have hgA : gT z.re ≤ 2 * (1 + z.re) := min_le_left _ _
    have hgB : gT z.re ≤ 2 / 3 * (1 - z.re) := min_le_right _ _
    obtain ⟨t, ht1, ht2, hteq⟩ : ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ -γ / 2 + (1 - γ) * t = z.re := by
      rcases eq_or_lt_of_le hγ1 with e | hlt
      · refine ⟨0, by norm_num, by norm_num, ?_⟩
        have : gT z.re = 1 := le_antisymm (gT_le_one _) (e ▸ hγg)
        rw [gT_eq_one this, e]; norm_num
      · have hpos : 0 < 1 - γ := by linarith
        refine ⟨(z.re + γ / 2) / (1 - γ), ?_, ?_, ?_⟩
        · rw [le_div_iff₀ hpos]; linarith
        · rw [div_le_iff₀ hpos]; linarith
        · rw [mul_div_cancel₀ _ hpos.ne']; ring
    obtain ⟨i, hi1, hi2⟩ := path_find hS ht1 ht2
    have hstep := hS.step i
    have hpos : 0 < X (u i.succ) - X (u i.castSucc) := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t - X (u i.castSucc)) / (X (u i.succ) - X (u i.castSucc)) :=
      ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hpos.le
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hpos]; linarith
    have hst : s * (X (u i.succ) - X (u i.castSucc)) = t - X (u i.castSucc) := by
      rw [hs]; exact div_mul_cancel₀ _ hpos.ne'
    have hw : (1 - s) • (bv (u i.castSucc) : EN N) + s • bv (u i.succ) ∈
        hullSet {c, u i.castSucc, u i.succ} :=
      hullSet_mono (Finset.subset_insert _ _)
        (pair_mem_hullSet _ _ (by linarith) hs0 (by ring))
    have hy : γ • (bv c : EN N) + (1 - γ) • ((1 - s) • (bv (u i.castSucc) : EN N) +
        s • bv (u i.succ)) ∈ hullSet {c, u i.castSucc, u i.succ} :=
      convex_hullSet _ (bv_mem_hullSet (Finset.mem_insert_self _ _)) hw hγ0 (by linarith)
        (by ring)
    have hxy : xfL X (γ • (bv c : EN N) + (1 - γ) • ((1 - s) • (bv (u i.castSucc) : EN N) +
        s • bv (u i.succ))) = z.re := by
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, xfL_bv, xfL_bv, xfL_bv,
        hS.apex, ← hteq]
      simp only [smul_eq_mul]
      have : (1 - s) * X (u i.castSucc) + s * X (u i.succ) = t := by linarith
      rw [this]; ring
    have hcy : (γ • (bv c : EN N) + (1 - γ) • ((1 - s) • (bv (u i.castSucc) : EN N) +
        s • bv (u i.succ))) c = γ := by
      simp [bv_apply, (hS.ne _).symm]
    refine ⟨_, ⟨i, hy⟩, ?_⟩
    apply Complex.ext
    · exact hxy
    · show fH h (xfL X _) + _ * rho h (xfL X _) = z.im
      rw [hxy, hcy, hγρ]; ring

lemma PhiS_eq (X : Fin N → ℝ) (h : ℝ → ℝ) (c : Fin N) (y : EN N) :
    PhiS X h c y = ((xfL X y : ℝ) : ℂ) +
      ((fH h (xfL X y) + y c * rho h (xfL X y) : ℝ) : ℂ) * Complex.I :=
  Complex.mk_eq_add_mul_I _ _

lemma PhiS_continuousOn (hS : SheetOK X c u) (hh : HoleFn h) :
    ContinuousOn (PhiS X h c) (Fan c u) := by
  have hG : ContinuousOn (fun y : EN N => y c * rho h (xfL X y)) (Fan c u) := by
    intro y₀ hy₀
    obtain ⟨b1, b2, b3, b4⟩ := fan_bounds hS hy₀
    by_cases hg : gT (xfL X y₀) = 0
    · have hend := gT_eq_zero b3 b4 hg
      have hc0 : y₀ c = 0 := by rw [hg] at b2; linarith
      have hval : y₀ c * rho h (xfL X y₀) = 0 := by rw [hc0, zero_mul]
      have hup : Filter.Tendsto (fun y : EN N => gU (xfL X y)) (nhdsWithin y₀ (Fan c u))
          (nhds 0) := by
        have h1 : Continuous fun y : EN N => gU (xfL X y) := continuous_gU.comp (continuous_xfL X)
        have h2 := (h1.tendsto y₀).mono_left (nhdsWithin_le_nhds (s := Fan c u))
        rwa [gU_end hend] at h2
      show Filter.Tendsto _ _ (nhds (y₀ c * rho h (xfL X y₀)))
      rw [hval]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · refine eventually_nhdsWithin_of_forall fun y hy => ?_
        obtain ⟨c1, c2, c3, c4⟩ := fan_bounds hS hy
        exact mul_nonneg c1 (rho_nonneg hh c3 c4)
      · refine eventually_nhdsWithin_of_forall fun y hy => ?_
        obtain ⟨c1, c2, c3, c4⟩ := fan_bounds hS hy
        have := mul_rho_le hh c3 c4 c2
        have := fH_nonneg h (xfL X y)
        linarith
    · apply ContinuousAt.continuousWithinAt
      have h1 : ContinuousAt (rho h) (xfL X y₀) :=
        ((continuous_gU.sub (continuous_fH hh.cont)).continuousAt).div
          continuous_gT.continuousAt hg
      exact (continuous_coord c).continuousAt.mul
        (ContinuousAt.comp (f := xfL X) h1 (continuous_xfL X).continuousAt)
  have hF : ContinuousOn (fun y : EN N => fH h (xfL X y) + y c * rho h (xfL X y)) (Fan c u) :=
    ((continuous_fH hh.cont).comp (continuous_xfL X)).continuousOn.add hG
  have hfun : PhiS X h c = fun y : EN N => ((xfL X y : ℝ) : ℂ) +
      ((fH h (xfL X y) + y c * rho h (xfL X y) : ℝ) : ℂ) * Complex.I :=
    funext fun y => PhiS_eq X h c y
  rw [hfun]
  exact ((Complex.continuous_ofReal.comp (continuous_xfL X)).continuousOn).add
    ((Complex.continuous_ofReal.comp_continuousOn hF).mul continuousOn_const)

end Sheet

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section TwoSheets

variable {N : ℕ}

structure TwoSheet (X : Fin N → ℝ) (h : ℝ → ℝ) (ca cb : Fin N) {m : ℕ}
    (u l : Fin (m + 1) → Fin N) : Prop where
  up : SheetOK X ca u
  lo : SheetOK X cb l
  hole : HoleFn h
  ne : ca ≠ cb
  pos : ∀ k, X (l k) = X (u k)
  ub : ∀ k, u k ≠ cb
  la : ∀ k, l k ≠ ca
  node : ∀ k, u k = l k → h (X (u k)) ≤ 0
  seam : ∀ i : Fin m, u i.castSucc = l i.castSucc → u i.succ = l i.succ →
    ∀ x, X (u i.castSucc) ≤ x → x ≤ X (u i.succ) → h x ≤ 0
  zero : ∀ i : Fin m, ∀ x, X (u i.castSucc) ≤ x → x ≤ X (u i.succ) → h x ≤ 0 →
    (u i.castSucc = l i.castSucc ∧ u i.succ = l i.succ) ∨
    (x = X (u i.castSucc) ∧ u i.castSucc = l i.castSucc) ∨
    (x = X (u i.succ) ∧ u i.succ = l i.succ)

variable {X : Fin N → ℝ} {h : ℝ → ℝ} {ca cb : Fin N} {m : ℕ} {u l : Fin (m + 1) → Fin N}

lemma TwoSheet.shared (hT : TwoSheet X h ca cb u l) {k k' : Fin (m + 1)} (hk : u k = l k') :
    k = k' := by
  apply hT.up.mono.injective
  show X (u k) = X (u k')
  rw [hk, hT.pos]

lemma base_pt {c : Fin N} (hS : SheetOK X c u) (i : Fin m) {y : EN N}
    (hy : y ∈ hullSet {c, u i.castSucc, u i.succ}) (hc : y c = 0) :
    y (u i.castSucc) + y (u i.succ) = 1 ∧ 0 ≤ y (u i.castSucc) ∧ 0 ≤ y (u i.succ) ∧
    xfL X y - X (u i.castSucc) = y (u i.succ) * (X (u i.succ) - X (u i.castSucc)) ∧
    X (u i.succ) - xfL X y = y (u i.castSucc) * (X (u i.succ) - X (u i.castSucc)) := by
  obtain ⟨-, h2, -, h4, h5, h6⟩ := fan_pt hS i hy
  rw [hc] at h2 h6
  have hα : y (u i.castSucc) = 1 - y (u i.succ) := by linarith
  refine ⟨by linarith, h4, h5, ?_, ?_⟩
  · rw [h6, hα]; ring
  · rw [h6, hα]; ring

lemma cross_mem (hT : TwoSheet X h ca cb u l) (i : Fin m) {y : EN N}
    (hy : y ∈ hullSet {ca, u i.castSucc, u i.succ}) (hc : y ca = 0) (hz : h (xfL X y) ≤ 0) :
    y ∈ hullSet {cb, l i.castSucc, l i.succ} := by
  obtain ⟨h2, h4, h5, hxa, hxb⟩ := base_pt hT.up i hy hc
  have hstep := hT.up.step i
  have hpos : 0 < X (u i.succ) - X (u i.castSucc) := by linarith
  have hx1 : X (u i.castSucc) ≤ xfL X y := by
    have := mul_nonneg h5 hpos.le; linarith
  have hx2 : xfL X y ≤ X (u i.succ) := by
    have := mul_nonneg h4 hpos.le; linarith
  have key : (y (u i.castSucc) ≠ 0 → u i.castSucc = l i.castSucc) ∧
      (y (u i.succ) ≠ 0 → u i.succ = l i.succ) := by
    rcases hT.zero i _ hx1 hx2 hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨fun _ => e1, fun _ => e2⟩
    · refine ⟨fun _ => e2, fun hne => absurd ?_ hne⟩
      have h8 : y (u i.succ) * (X (u i.succ) - X (u i.castSucc)) = 0 := by linarith
      rcases mul_eq_zero.1 h8 with h7 | h7
      · exact h7
      · linarith
    · refine ⟨fun hne => absurd ?_ hne, fun _ => e2⟩
      have h8 : y (u i.castSucc) * (X (u i.succ) - X (u i.castSucc)) = 0 := by linarith
      rcases mul_eq_zero.1 h8 with h7 | h7
      · exact h7
      · linarith
  refine ⟨hy.1, hy.2.1, fun v hv => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  by_cases hva : v = ca
  · rw [hva, hc]
  · by_cases hvp : v = u i.castSucc
    · by_contra hne
      rw [hvp] at hne hv
      exact hv.2.1 (key.1 hne)
    · by_cases hvq : v = u i.succ
      · by_contra hne
        rw [hvq] at hne hv
        exact hv.2.2 (key.2 hne)
      · apply hy.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hva, hvp, hvq⟩

lemma cross_zero (hT : TwoSheet X h ca cb u l) {y : EN N} (hy : y ∈ Fan ca u)
    (hy' : y ∈ Fan cb l) : y ca = 0 ∧ y cb = 0 ∧ h (xfL X y) ≤ 0 := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := hy'
  have hca : y ca = 0 := by
    apply hj.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hT.ne, (hT.la _).symm, (hT.la _).symm⟩
  have hcb : y cb = 0 := by
    apply hi.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hT.ne.symm, (hT.ub _).symm, (hT.ub _).symm⟩
  refine ⟨hca, hcb, ?_⟩
  obtain ⟨h2, h4, h5, hxa, hxb⟩ := base_pt hT.up i hi hca
  have hstep := hT.up.step i
  have hpos : 0 < X (u i.succ) - X (u i.castSucc) := by linarith
  have hsh : ∀ k : Fin (m + 1), y (u k) ≠ 0 → u k = l k := by
    intro k hk
    have hmem : u k ∈ ({cb, l j.castSucc, l j.succ} : Finset (Fin N)) := by
      by_contra hn; exact hk (hj.2.2 _ hn)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact absurd e (hT.ub k)
    · have := hT.shared e; rw [this]; rw [this] at e; exact e
    · have := hT.shared e; rw [this]; rw [this] at e; exact e
  by_cases hα : y (u i.castSucc) = 0
  · have hβ : y (u i.succ) = 1 := by linarith
    have hx : xfL X y = X (u i.succ) := by
      rw [hα, zero_mul] at hxb; linarith
    rw [hx]
    exact hT.node _ (hsh _ (by rw [hβ]; exact one_ne_zero))
  · by_cases hβ : y (u i.succ) = 0
    · have hx : xfL X y = X (u i.castSucc) := by
        rw [hβ, zero_mul] at hxa; linarith
      rw [hx]
      exact hT.node _ (hsh _ hα)
    · refine hT.seam i (hsh _ hα) (hsh _ hβ) _ ?_ ?_
      · have := mul_nonneg h5 hpos.le; linarith
      · have := mul_nonneg h4 hpos.le; linarith

open Classical in
def PsiD (X : Fin N → ℝ) (h : ℝ → ℝ) (ca cb : Fin N) {m : ℕ} (u : Fin (m + 1) → Fin N)
    (y : EN N) : ℂ :=
  if y ∈ Fan ca u then PhiS X h ca y else conj (PhiS X h cb y)

lemma PsiD_up (y : EN N) (hy : y ∈ Fan ca u) : PsiD X h ca cb u y = PhiS X h ca y := by
  unfold PsiD; rw [if_pos hy]

lemma PhiS_base {c : Fin N} {y : EN N} (hc : y c = 0) (hz : h (xfL X y) ≤ 0) :
    PhiS X h c y = ⟨xfL X y, 0⟩ := by
  unfold PhiS
  rw [hc, zero_mul, add_zero, fH_eq_zero.2 hz]

lemma PsiD_lo (hT : TwoSheet X h ca cb u l) (y : EN N) (hy : y ∈ Fan cb l) :
    PsiD X h ca cb u y = conj (PhiS X h cb y) := by
  unfold PsiD
  by_cases hyu : y ∈ Fan ca u
  · rw [if_pos hyu]
    obtain ⟨e1, e2, e3⟩ := cross_zero hT hyu hy
    rw [PhiS_base e1 e3, PhiS_base e2 e3]
    apply Complex.ext <;> simp
  · rw [if_neg hyu]

lemma isClosed_hullSet (s : Finset (Fin N)) : IsClosed (hullSet s) := by
  rw [← convexHull_map_bv]
  exact ((Finset.finite_toSet (s.map bvEmb)).isCompact_convexHull ℝ).isClosed

lemma isClosed_Fan (c : Fin N) {m : ℕ} (u : Fin (m + 1) → Fin N) : IsClosed (Fan c u) := by
  have : Fan c u = ⋃ i : Fin m, hullSet {c, u i.castSucc, u i.succ} := by
    ext y; simp only [Fan, mem_iUnion]; rfl
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_hullSet _

lemma PsiD_continuousOn (hT : TwoSheet X h ca cb u l) :
    ContinuousOn (PsiD X h ca cb u) (Fan ca u ∪ Fan cb l) := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Fan ca u) (isClosed_Fan cb l)
  · exact (PhiS_continuousOn hT.up hT.hole).congr fun y hy => PsiD_up y hy
  · exact (Complex.continuous_conj.comp_continuousOn (PhiS_continuousOn hT.lo hT.hole)).congr
      fun y hy => PsiD_lo hT y hy

lemma PsiD_inj_cross (hT : TwoSheet X h ca cb u l) {y y' : EN N} (hy : y ∈ Fan ca u)
    (hy' : y' ∈ Fan cb l) (heq : PhiS X h ca y = conj (PhiS X h cb y')) : y = y' := by
  have hx : xfL X y = xfL X y' := by
    have := congrArg Complex.re heq
    simpa [PhiS] using this
  have him : fH h (xfL X y) + y ca * rho h (xfL X y) =
      -(fH h (xfL X y') + y' cb * rho h (xfL X y')) := by
    have := congrArg Complex.im heq
    simpa [PhiS] using this
  rw [← hx] at him
  obtain ⟨b1, b2, b3, b4⟩ := fan_bounds hT.up hy
  obtain ⟨c1, c2, c3, c4⟩ := fan_bounds hT.lo hy'
  rw [← hx] at c2
  have hf := fH_nonneg h (xfL X y)
  have hρ := rho_nonneg hT.hole b3 b4
  have p1 := mul_nonneg b1 hρ
  have p2 := mul_nonneg c1 hρ
  have hf0 : fH h (xfL X y) = 0 := by linarith
  have hp1 : y ca * rho h (xfL X y) = 0 := by linarith
  have hp2 : y' cb * rho h (xfL X y) = 0 := by linarith
  have hzero : ∀ γ : ℝ, γ ≤ gT (xfL X y) → 0 ≤ γ → γ * rho h (xfL X y) = 0 → γ = 0 := by
    intro γ hγ hγ0 hmul
    rcases mul_eq_zero.1 hmul with e | e
    · exact e
    · have hend : xfL X y = -1 ∨ xfL X y = 1 := by
        by_contra hcon
        push Not at hcon
        exact (rho_pos hT.hole (lt_of_le_of_ne b3 (Ne.symm hcon.1))
          (lt_of_le_of_ne b4 hcon.2)).ne' e
      rw [gT_end hend] at hγ
      linarith
  have hca : y ca = 0 := hzero _ b2 b1 hp1
  have hcb' : y' cb = 0 := hzero _ c2 c1 hp2
  obtain ⟨i, hi⟩ := hy
  have hmem := cross_mem hT i hi hca (fH_eq_zero.1 hf0)
  have hcb : y cb = 0 := by
    apply hi.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hT.ne.symm, (hT.ub _).symm, (hT.ub _).symm⟩
  exact fan_base hT.lo ⟨i, hmem⟩ hy' (hcb.trans hcb'.symm) hx

lemma PsiD_injOn (hT : TwoSheet X h ca cb u l) :
    InjOn (PsiD X h ca cb u) (Fan ca u ∪ Fan cb l) := by
  intro y hy y' hy' heq
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · rw [PsiD_up y hy, PsiD_up y' hy'] at heq
    exact PhiS_injOn hT.up hT.hole hy hy' heq
  · rw [PsiD_up y hy, PsiD_lo hT y' hy'] at heq
    exact PsiD_inj_cross hT hy hy' heq
  · rw [PsiD_lo hT y hy, PsiD_up y' hy'] at heq
    exact (PsiD_inj_cross hT hy' hy heq.symm).symm
  · rw [PsiD_lo hT y hy, PsiD_lo hT y' hy'] at heq
    exact PhiS_injOn hT.lo hT.hole hy hy' ((starRingEnd ℂ).injective heq)

def modelH (h : ℝ → ℝ) : Set ℂ := {z | z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ h z.re ≤ z.im ^ 2}

lemma mem_modelH_iff (h : ℝ → ℝ) (z : ℂ) :
    z ∈ modelH h ↔ -1 ≤ z.re ∧ z.re ≤ 1 ∧ fH h z.re ≤ |z.im| ∧ |z.im| ≤ gU z.re := by
  constructor
  · rintro ⟨h1, h2⟩
    have hre : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (max_le (sq_nonneg _) h2)
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
  · rintro ⟨h1, h2, h3, h4⟩
    have hre : 0 ≤ 1 - z.re ^ 2 := by nlinarith
    constructor
    · have h5 := (Real.le_sqrt (abs_nonneg _) hre).1 h4
      rw [sq_abs] at h5
      linarith
    · have h5 := (Real.sqrt_le_iff.1 h3).2
      rw [sq_abs] at h5
      exact (le_max_right _ _).trans h5

lemma PsiD_mem (hT : TwoSheet X h ca cb u l) {y : EN N} (hy : y ∈ Fan ca u ∪ Fan cb l) :
    PsiD X h ca cb u y ∈ modelH h := by
  rw [mem_modelH_iff]
  rcases hy with hy | hy
  · rw [PsiD_up y hy]
    obtain ⟨h1, h2, h3, h4⟩ := PhiS_mem hT.up hT.hole hy
    have h5 : 0 ≤ (PhiS X h ca y).im := (fH_nonneg _ _).trans h3
    rw [abs_of_nonneg h5]
    exact ⟨h1, h2, h3, h4⟩
  · rw [PsiD_lo hT y hy]
    obtain ⟨h1, h2, h3, h4⟩ := PhiS_mem hT.lo hT.hole hy
    have h5 : 0 ≤ (PhiS X h cb y).im := (fH_nonneg _ _).trans h3
    simp only [Complex.conj_re, Complex.conj_im, abs_neg]
    rw [abs_of_nonneg h5]
    exact ⟨h1, h2, h3, h4⟩

lemma PsiD_surj (hT : TwoSheet X h ca cb u l) {z : ℂ} (hz : z ∈ modelH h) :
    ∃ y ∈ Fan ca u ∪ Fan cb l, PsiD X h ca cb u y = z := by
  rw [mem_modelH_iff] at hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  by_cases him : 0 ≤ z.im
  · rw [abs_of_nonneg him] at h3 h4
    obtain ⟨y, hy, hyz⟩ := PhiS_surj hT.up hT.hole h1 h2 h3 h4
    exact ⟨y, Or.inl hy, by rw [PsiD_up y hy, hyz]⟩
  · push Not at him
    rw [abs_of_neg him] at h3 h4
    obtain ⟨y, hy, hyz⟩ := PhiS_surj (z := conj z) hT.lo hT.hole (by simpa using h1)
      (by simpa using h2) (by simpa using h3) (by simpa using h4)
    exact ⟨y, Or.inr hy, by rw [PsiD_lo hT y hy, hyz, Complex.conj_conj]⟩

end TwoSheets

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section FanData

variable {N : ℕ}

def fanTris (ca cb : Fin N) {m : ℕ} (u l : Fin (m + 1) → Fin N) : List (Fin N × Fin N × Fin N) :=
  (List.ofFn fun i : Fin m => (ca, u i.castSucc, u i.succ)) ++
    (List.ofFn fun i : Fin m => (cb, l i.succ, l i.castSucc))

lemma mem_space_fanTris (ca cb : Fin N) {m : ℕ} (u l : Fin (m + 1) → Fin N) (y : EN N) :
    y ∈ (cplx (fanTris ca cb u l)).space ↔ y ∈ Fan ca u ∨ y ∈ Fan cb l := by
  rw [mem_cplx_space]
  have hcomm : ∀ i : Fin m, triSet (cb, l i.succ, l i.castSucc) = {cb, l i.castSucc, l i.succ} := by
    intro i
    show ({cb, l i.succ, l i.castSucc} : Finset (Fin N)) = {cb, l i.castSucc, l i.succ}
    rw [Finset.pair_comm]
  constructor
  · rintro ⟨t, ht, hy⟩
    rw [fanTris, List.mem_append, List.mem_ofFn, List.mem_ofFn] at ht
    rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, hy⟩
    · exact Or.inr ⟨i, by rw [← hcomm]; exact hy⟩
  · rintro (⟨i, hy⟩ | ⟨i, hy⟩)
    · refine ⟨(ca, u i.castSucc, u i.succ), ?_, hy⟩
      rw [fanTris, List.mem_append, List.mem_ofFn, List.mem_ofFn]
      exact Or.inl ⟨i, rfl⟩
    · refine ⟨(cb, l i.succ, l i.castSucc), ?_, by rw [hcomm]; exact hy⟩
      rw [fanTris, List.mem_append, List.mem_ofFn, List.mem_ofFn]
      exact Or.inr ⟨i, rfl⟩

lemma paramV_upper (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (h : ξ 2 ≤ ξ 1) :
    paramV c ξ = ξ 0 • bv (c 0) + (ξ 1 - ξ 2) • bv (c 1) + (2 * ξ 2) • bv (c 2) := by
  unfold paramV
  rw [max_eq_left (by linarith), min_eq_right h, max_eq_right (by linarith), zero_smul, add_zero]

lemma paramV_lower (c : Fin 4 → Fin N) {ξ : Fin 3 →₀ ℝ} (h : ξ 1 ≤ ξ 2) :
    paramV c ξ = ξ 0 • bv (c 0) + (ξ 2 - ξ 1) • bv (c 3) + (2 * ξ 1) • bv (c 2) := by
  unfold paramV
  rw [max_eq_right (by linarith), min_eq_left h, max_eq_left (by linarith), zero_smul, add_zero]
  abel

variable {X : Fin N → ℝ} {h : ℝ → ℝ} {c : Fin N} {m : ℕ} {u : Fin (m + 1) → Fin N}

lemma f_add_gT_rho (hh : HoleFn h) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    fH h x + gT x * rho h x = gU x := by
  rcases eq_or_lt_of_le (gT_nonneg h1 h2) with e | hpos
  · have hend := gT_eq_zero h1 h2 e.symm
    rw [← e, zero_mul, add_zero, fH_end hh hend, gU_end hend]
  · rw [rho, mul_div_cancel₀ _ hpos.ne']; ring

lemma outer_pt (hS : SheetOK X c u) (hh : HoleFn h) {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2)
    (hle : ξ 2 ≤ ξ 1) :
    ξ 0 • bv (u (Fin.last m)) + (ξ 1 - ξ 2) • bv c + (2 * ξ 2) • bv (u 0) ∈ Fan c u ∧
    PhiS X h c (ξ 0 • bv (u (Fin.last m)) + (ξ 1 - ξ 2) • bv c + (2 * ξ 2) • bv (u 0)) =
      ⟨aC ξ, gU (aC ξ)⟩ := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  have hm := hS.pos
  have ha : aC ξ = ξ 0 - (ξ 1 + ξ 2) / 2 - ξ 2 := by unfold aC; rw [min_eq_right hle]
  have hz' : ξ 2 = 0 ∨ ξ 0 = 0 := by
    rcases hz with hz | hz | hz
    · exact Or.inr hz
    · exact Or.inl (by linarith)
    · exact Or.inl hz
  have hmem : ξ 0 • (bv (u (Fin.last m)) : EN N) + (ξ 1 - ξ 2) • bv c + (2 * ξ 2) • bv (u 0) ∈
      Fan c u := by
    rcases hz' with hz | hz
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      rw [hlast, hz, mul_zero, zero_smul, add_zero, sub_zero, add_comm]
      refine hullSet_mono ?_ (pair_mem_hullSet c (u (Fin.last m)) h1 h0 (by linarith))
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    · refine ⟨⟨0, hm⟩, ?_⟩
      have hzero : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
      rw [hzero, hz, zero_smul, zero_add]
      refine hullSet_mono ?_ (pair_mem_hullSet c (u 0) (by linarith) (by linarith) (by linarith))
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
  refine ⟨hmem, ?_⟩
  have hx : xfL X (ξ 0 • (bv (u (Fin.last m)) : EN N) + (ξ 1 - ξ 2) • bv c +
      (2 * ξ 2) • bv (u 0)) = aC ξ := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, xfL_bv, xfL_bv, xfL_bv, hS.apex,
      hS.left, hS.right, ha]
    simp only [smul_eq_mul]
    ring
  have hc : (ξ 0 • (bv (u (Fin.last m)) : EN N) + (ξ 1 - ξ 2) • bv c + (2 * ξ 2) • bv (u 0)) c =
      ξ 1 - ξ 2 := by
    simp [bv_apply, (hS.ne _).symm]
  obtain ⟨b1, b2⟩ := aC_bounds ⟨⟨h0, h1, h2⟩, hsum, hz⟩
  have hg : gT (aC ξ) = ξ 1 - ξ 2 := by
    unfold gT
    rw [ha]
    rcases hz' with hz | hz
    · rw [min_eq_right (by rw [hz]; linarith)]; rw [hz]; linarith
    · rw [min_eq_left (by rw [hz]; linarith)]; rw [hz]; linarith
  apply Complex.ext
  · exact hx
  · show fH h (xfL X _) + _ * rho h (xfL X _) = gU (aC ξ)
    rw [hx, hc, ← hg]
    exact f_add_gT_rho hh b1 b2

lemma hole_pt (hS : SheetOK X c u) {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) (hle : ξ 2 ≤ ξ 1)
    (i i' : Fin m) (hii : i'.castSucc = i.succ) (cj r : ℝ) (hS1 : X (u i.castSucc) = cj - r)
    (hH : X (u i.succ) = cj - r / 2) (hS2 : X (u i'.succ) = cj + r) :
    ξ 0 • bv (u i'.succ) + (ξ 1 - ξ 2) • bv (u i.succ) + (2 * ξ 2) • bv (u i.castSucc) ∈ Fan c u ∧
    PhiS X h c (ξ 0 • bv (u i'.succ) + (ξ 1 - ξ 2) • bv (u i.succ) +
      (2 * ξ 2) • bv (u i.castSucc)) = ⟨cj + r * aC ξ, fH h (cj + r * aC ξ)⟩ := by
  obtain ⟨⟨h0, h1, h2⟩, hsum, hz⟩ := hξ
  have ha : aC ξ = ξ 0 - (ξ 1 + ξ 2) / 2 - ξ 2 := by unfold aC; rw [min_eq_right hle]
  have hz' : ξ 2 = 0 ∨ ξ 0 = 0 := by
    rcases hz with hz | hz | hz
    · exact Or.inr hz
    · exact Or.inl (by linarith)
    · exact Or.inl hz
  have hmem : ξ 0 • (bv (u i'.succ) : EN N) + (ξ 1 - ξ 2) • bv (u i.succ) +
      (2 * ξ 2) • bv (u i.castSucc) ∈ Fan c u := by
    rcases hz' with hz | hz
    · refine ⟨i', ?_⟩
      rw [hii, hz, mul_zero, zero_smul, add_zero, sub_zero, add_comm]
      refine hullSet_mono ?_ (pair_mem_hullSet (u i.succ) (u i'.succ) h1 h0 (by linarith))
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    · refine ⟨i, ?_⟩
      rw [hz, zero_smul, zero_add, add_comm]
      refine hullSet_mono ?_ (pair_mem_hullSet (u i.castSucc) (u i.succ) (by linarith)
        (by linarith) (by linarith))
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
  refine ⟨hmem, ?_⟩
  have hx : xfL X (ξ 0 • (bv (u i'.succ) : EN N) + (ξ 1 - ξ 2) • bv (u i.succ) +
      (2 * ξ 2) • bv (u i.castSucc)) = cj + r * aC ξ := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, xfL_bv, xfL_bv, xfL_bv, hS1, hH, hS2, ha]
    simp only [smul_eq_mul]
    have : ξ 0 = 1 - ξ 1 - ξ 2 := by linarith
    rw [this]; ring
  have hc : (ξ 0 • (bv (u i'.succ) : EN N) + (ξ 1 - ξ 2) • bv (u i.succ) +
      (2 * ξ 2) • bv (u i.castSucc)) c = 0 := by
    simp [bv_apply, (hS.ne _).symm]
  apply Complex.ext
  · exact hx
  · show fH h (xfL X _) + _ * rho h (xfL X _) = fH h (cj + r * aC ξ)
    rw [hx, hc, zero_mul, add_zero]

end FanData

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section Params

variable {N : ℕ} {X : Fin N → ℝ} {h : ℝ → ℝ} {ca cb : Fin N} {m : ℕ} {u l : Fin (m + 1) → Fin N}

theorem outer_param (hT : TwoSheet X h ca cb u l) (hl0 : l 0 = u 0)
    (hll : l (Fin.last m) = u (Fin.last m)) {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) :
    PsiD X h ca cb u (paramV ![u (Fin.last m), ca, u 0, cb] ξ) = ⟨aC ξ, circIm ξ⟩ := by
  by_cases hle : ξ 2 ≤ ξ 1
  · rw [paramV_upper _ hle]
    show PsiD X h ca cb u (ξ 0 • bv (u (Fin.last m)) + (ξ 1 - ξ 2) • bv ca +
      (2 * ξ 2) • bv (u 0)) = _
    obtain ⟨hmem, hval⟩ := outer_pt hT.up hT.hole hξ hle
    rw [PsiD_up _ hmem, hval]
    unfold circIm gU
    rw [if_pos hle]
  · push Not at hle
    rw [paramV_lower _ hle.le]
    show PsiD X h ca cb u (ξ 0 • bv (u (Fin.last m)) + (ξ 2 - ξ 1) • bv cb +
      (2 * ξ 1) • bv (u 0)) = _
    have hle' : (swap12 ξ) 2 ≤ (swap12 ξ) 1 := by
      simp only [swap12, mk3_one, mk3_two]; exact hle.le
    obtain ⟨hmem, hval⟩ := outer_pt hT.lo hT.hole (swap12_mem hξ) hle'
    simp only [swap12, mk3_zero, mk3_one, mk3_two] at hmem hval
    rw [hl0, hll] at hmem hval
    rw [PsiD_lo hT _ hmem, hval]
    have ha : aC (mk3 (ξ 0) (ξ 2) (ξ 1)) = aC ξ := aC_swap12 ξ
    rw [ha]
    unfold circIm gU
    rw [if_neg (not_le.2 hle)]
    apply Complex.ext <;> simp

theorem hole_param (hT : TwoSheet X h ca cb u l) (i i' : Fin m) (hii : i'.castSucc = i.succ)
    (cj r : ℝ) (hS1 : X (u i.castSucc) = cj - r) (hH : X (u i.succ) = cj - r / 2)
    (hS2 : X (u i'.succ) = cj + r) (hsh1 : u i.castSucc = l i.castSucc)
    (hsh2 : u i'.succ = l i'.succ)
    (hF : ∀ a : ℝ, -1 ≤ a → a ≤ 1 → fH h (cj + r * a) = r * gU a)
    {ξ : Fin 3 →₀ ℝ} (hξ : ξ ∈ B2) :
    PsiD X h ca cb u (paramV ![u i'.succ, l i.succ, u i.castSucc, u i.succ] ξ) =
      ⟨cj + r * aC ξ, -(r * circIm ξ)⟩ := by
  obtain ⟨b1, b2⟩ := aC_bounds hξ
  by_cases hle : ξ 2 ≤ ξ 1
  · rw [paramV_upper _ hle]
    show PsiD X h ca cb u (ξ 0 • bv (u i'.succ) + (ξ 1 - ξ 2) • bv (l i.succ) +
      (2 * ξ 2) • bv (u i.castSucc)) = _
    obtain ⟨hmem, hval⟩ := hole_pt (h := h) hT.lo hξ hle i i' hii cj r
      (by rw [hT.pos, hS1]) (by rw [hT.pos, hH]) (by rw [hT.pos, hS2])
    rw [← hsh1, ← hsh2] at hmem hval
    rw [PsiD_lo hT _ hmem, hval, hF _ b1 b2]
    unfold circIm gU
    rw [if_pos hle]
    apply Complex.ext <;> simp
  · push Not at hle
    rw [paramV_lower _ hle.le]
    show PsiD X h ca cb u (ξ 0 • bv (u i'.succ) + (ξ 2 - ξ 1) • bv (u i.succ) +
      (2 * ξ 1) • bv (u i.castSucc)) = _
    have hle' : (swap12 ξ) 2 ≤ (swap12 ξ) 1 := by
      simp only [swap12, mk3_one, mk3_two]; exact hle.le
    obtain ⟨hmem, hval⟩ := hole_pt (h := h) hT.up (swap12_mem hξ) hle' i i' hii cj r hS1 hH hS2
    simp only [swap12, mk3_zero, mk3_one, mk3_two] at hmem hval
    have ha : aC (mk3 (ξ 0) (ξ 2) (ξ 1)) = aC ξ := aC_swap12 ξ
    rw [ha] at hval
    rw [PsiD_up _ hmem, hval, hF _ b1 b2]
    unfold circIm gU
    rw [if_neg (not_le.2 hle)]
    apply Complex.ext <;> simp

end Params

section Standard

open ModularFunctor

lemma cplx_space_compact {N : ℕ} (T : List (Fin N × Fin N × Fin N)) : IsCompact (cplx T).space :=
  (cplx_faces_finite T).isCompact_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull ℝ)

instance {N : ℕ} {ι : Type} (D : SData N ι) : CompactSpace D.X :=
  isCompact_iff_compactSpace.1 (cplx_space_compact D.tris)

variable {n : ℕ} (D : SData 12 (Fin n)) (X : Fin 12 → ℝ) (h : ℝ → ℝ) {m : ℕ}
  (u l : Fin (m + 1) → Fin 12)

def chartFun (hT : TwoSheet X h 6 7 u l)
    (hspace : ∀ y : EN 12, y ∈ D.K.space ↔ y ∈ Fan 6 u ∨ y ∈ Fan 7 l)
    (hmodel : ∀ z : ℂ, z ∈ modelSurface n ↔ z ∈ modelH h) (y : D.X) : modelSurface n :=
  ⟨PsiD X h 6 7 u (y : EN 12), (hmodel _).2 (PsiD_mem hT ((hspace _).1 y.2))⟩

lemma chartFun_bijective (hT : TwoSheet X h 6 7 u l)
    (hspace : ∀ y : EN 12, y ∈ D.K.space ↔ y ∈ Fan 6 u ∨ y ∈ Fan 7 l)
    (hmodel : ∀ z : ℂ, z ∈ modelSurface n ↔ z ∈ modelH h) :
    Function.Bijective (chartFun D X h u l hT hspace hmodel) := by
  constructor
  · intro y y' heq
    exact Subtype.ext (PsiD_injOn hT ((hspace _).1 y.2) ((hspace _).1 y'.2)
      (congrArg Subtype.val heq))
  · intro z
    obtain ⟨y, hy, hyz⟩ := PsiD_surj hT ((hmodel _).1 z.2)
    exact ⟨⟨y, (hspace _).2 hy⟩, Subtype.ext hyz⟩

lemma chartFun_continuous (hT : TwoSheet X h 6 7 u l)
    (hspace : ∀ y : EN 12, y ∈ D.K.space ↔ y ∈ Fan 6 u ∨ y ∈ Fan 7 l)
    (hmodel : ∀ z : ℂ, z ∈ modelSurface n ↔ z ∈ modelH h) :
    Continuous (chartFun D X h u l hT hspace hmodel) :=
  Continuous.subtype_mk ((PsiD_continuousOn hT).comp_continuous continuous_subtype_val
    fun y => (hspace _).1 y.2) _

def chartHomeo (hT : TwoSheet X h 6 7 u l)
    (hspace : ∀ y : EN 12, y ∈ D.K.space ↔ y ∈ Fan 6 u ∨ y ∈ Fan 7 l)
    (hmodel : ∀ z : ℂ, z ∈ modelSurface n ↔ z ∈ modelH h) : D.X ≃ₜ modelSurface n :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (chartFun_bijective D X h u l hT hspace hmodel))
    (chartFun_continuous D X h u l hT hspace hmodel)

def mkStandard (hD : D.Valid) (hT : TwoSheet X h 6 7 u l)
    (hspace : ∀ y : EN 12, y ∈ D.K.space ↔ y ∈ Fan 6 u ∨ y ∈ Fan 7 l)
    (hmodel : ∀ z : ℂ, z ∈ modelSurface n ↔ z ∈ modelH h)
    (hparam : ∀ (j : Fin n) (ξ : stdPLCircle),
      PsiD X h 6 7 u (paramV (D.cyc j) (ξ : Fin 3 →₀ ℝ)) = modelParam n j (circEquiv ξ : ℂ)) :
    StandardSurface n where
  toExtendedSurface := D.toES hD
  circle := circEquiv
  circle_vertex := circEquiv_vertex
  circle_reflect := circEquiv_reflect
  chart := chartHomeo D X h u l hT hspace hmodel
  numbering := Equiv.refl _
  chart_param := fun j t => hparam j t
  form_eq_zero := rfl

structure StdPack (n : ℕ) where
  D : SData 12 (Fin n)
  X : Fin 12 → ℝ
  h : ℝ → ℝ
  m : ℕ
  u : Fin (m + 1) → Fin 12
  l : Fin (m + 1) → Fin 12
  hD : D.Valid
  hT : TwoSheet X h 6 7 u l
  hspace : ∀ y : EN 12, y ∈ D.K.space ↔ y ∈ Fan 6 u ∨ y ∈ Fan 7 l
  hmodel : ∀ z : ℂ, z ∈ modelSurface n ↔ z ∈ modelH h
  hparam : ∀ (j : Fin n) (ξ : stdPLCircle),
    PsiD X h 6 7 u (paramV (D.cyc j) (ξ : Fin 3 →₀ ℝ)) = modelParam n j (circEquiv ξ : ℂ)

def StdPack.std {n : ℕ} (P : StdPack n) : StandardSurface n :=
  mkStandard P.D P.X P.h P.u P.l P.hD P.hT P.hspace P.hmodel P.hparam

end Standard

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate ModularFunctor

namespace GivenExample

noncomputable section

lemma norm_le_iff_sq (z : ℂ) {r : ℝ} (hr : 0 ≤ r) : ‖z‖ ≤ r ↔ z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) hr, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

lemma le_norm_iff_sq (z : ℂ) {r : ℝ} (hr : 0 ≤ r) : r ≤ ‖z‖ ↔ r ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
  rw [← sq_le_sq₀ hr (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith


def XD : Fin 12 → ℝ := ![-1, 0, 0, 0, 0, 1, -1 / 2, -1 / 2, 0, 0, 0, 0]

def uD : Fin 2 → Fin 12 := ![0, 5]

def hD : ℝ → ℝ := fun _ => -1

def dataD : SData 12 (Fin 1) where
  tris := fanTris 6 7 uD uD
  cyc := ![![5, 6, 0, 7]]
  lk := ![(false, [6, 5, 7]), (false, []), (false, []), (false, []), (false, []),
    (false, [6, 0, 7]), (false, [0, 5]), (false, [0, 5]), (false, []), (false, []), (false, []),
    (false, [])]

/-- Tables for the crossing numbers on `dataD`. -/
def certDU : List (ℕ × ℕ × ℕ × ℤ) :=
  []

/-- Tables for the crossing numbers on `dataD`. -/
def certDV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,5,0,1), (5,0,0,-1)]

lemma dataD_valid : dataD.Valid :=
  SData.valid_of_validB (by decide +kernel) (U := certDU) (V := certDV) (by decide +kernel)

lemma sheetD (c : Fin 12) (hc : XD c = -1 / 2) (hne : ∀ k, uD k ≠ c) : SheetOK XD c uD where
  apex := hc
  mono := Fin.strictMono_iff_lt_succ.2 (by
    intro i
    fin_cases i
    simp [XD, uD])
  left := by simp [XD, uD]
  right := by
    show XD (uD 1) = 1
    simp [XD, uD]
  ne := hne

lemma holeD : HoleFn hD where
  cont := continuous_const
  left := by norm_num [hD]
  right := by norm_num [hD]
  lt := by
    intro x h1 h2
    show (-1 : ℝ) < 1 - x ^ 2
    nlinarith

lemma twoD : TwoSheet XD hD 6 7 uD uD where
  up := sheetD 6 (by simp [XD]) (by decide)
  lo := sheetD 7 (by simp [XD]) (by decide)
  hole := holeD
  ne := by decide
  pos := fun _ => rfl
  ub := by decide
  la := by decide
  node := fun _ _ => by norm_num [hD]
  seam := fun _ _ _ _ _ _ => by norm_num [hD]
  zero := fun _ _ _ _ _ => Or.inl ⟨rfl, rfl⟩

lemma modelD (z : ℂ) : z ∈ modelSurface 1 ↔ z ∈ modelH hD := by
  show (‖z‖ ≤ 1 ∧ ∀ j : Fin 1, (j : ℕ) ≠ 0 → modelRadius 1 ≤ ‖z - modelCentre 1 j‖) ↔
    (z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ (-1 : ℝ) ≤ z.im ^ 2)
  rw [norm_le_iff_sq z zero_le_one, one_pow]
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨h1, by nlinarith [sq_nonneg z.im]⟩
  · rintro ⟨h1, -⟩
    refine ⟨h1, fun j hj => absurd ?_ hj⟩
    fin_cases j
    rfl

def packD : StdPack 1 :=
  ⟨dataD, XD, hD, 1, uD, uD, dataD_valid, twoD, fun y => mem_space_fanTris 6 7 uD uD y, modelD,
    (by
      intro j ξ
      fin_cases j
      have h0 : dataD.cyc 0 = ![uD (Fin.last 1), 6, uD 0, 7] := by decide
      show PsiD XD hD 6 7 uD (paramV (dataD.cyc 0) (ξ : Fin 3 →₀ ℝ)) = _
      rw [h0, outer_param twoD rfl rfl (circ_mem_B2 ξ)]
      rfl)⟩

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate ModularFunctor

namespace GivenExample

noncomputable section

lemma sqrt_sq_mul {r t : ℝ} (hr : 0 ≤ r) : Real.sqrt (r ^ 2 * t) = r * Real.sqrt t := by
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

lemma fH_scaled {h : ℝ → ℝ} {c r : ℝ} (hr : 0 ≤ r) {a : ℝ}
    (hmax : max 0 (h (c + r * a)) = r ^ 2 * (1 - a ^ 2)) : fH h (c + r * a) = r * gU a := by
  unfold fH gU
  rw [hmax, sqrt_sq_mul hr]


def XA : Fin 12 → ℝ := ![-1, -1 / 4, 1 / 4, 0, 0, 1, -1 / 2, -1 / 2, -1 / 8, -1 / 8, 0, 0]

def uA : Fin 5 → Fin 12 := ![0, 1, 8, 2, 5]

def lA : Fin 5 → Fin 12 := ![0, 1, 9, 2, 5]

def hA : ℝ → ℝ := fun x => 1 / 16 - x ^ 2

def dataA : SData 12 (Fin 2) where
  tris := fanTris 6 7 uA lA
  cyc := ![![5, 6, 0, 7], ![2, 9, 1, 8]]
  lk := ![(false, [6, 1, 7]), (false, [8, 6, 0, 7, 9]), (false, [8, 6, 5, 7, 9]), (false, []),
    (false, []), (false, [6, 2, 7]), (false, [0, 1, 8, 2, 5]), (false, [0, 1, 9, 2, 5]),
    (false, [1, 6, 2]), (false, [1, 7, 2]), (false, []), (false, [])]

/-- Tables for the crossing numbers on `dataA`. -/
def certAU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(6,7,0,1), (6,7,5,1), (6,7,6,1), (6,7,7,1), (7,6,0,-1), (7,6,5,-1), (7,6,6,-1), (7,6,7,-1)]

/-- Tables for the crossing numbers on `dataA`. -/
def certAV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,1,4,-1), (0,1,5,-1), (0,1,6,-1), (1,0,4,1), (1,0,5,1), (1,0,6,1), (1,6,0,1), (1,6,4,1), (1,6,5,1), (1,6,6,1), (1,7,5,1), (1,7,6,1), (2,5,7,-1), (2,6,3,-1), (2,6,7,-1), (5,2,7,1), (6,1,0,-1), (6,1,4,-1), (6,1,5,-1), (6,1,6,-1), (6,2,3,1), (6,2,7,1), (6,8,2,1), (6,8,3,1), (6,8,7,1), (7,1,5,-1), (7,1,6,-1), (7,9,6,-1), (8,6,2,-1), (8,6,3,-1), (8,6,7,-1), (9,7,6,1)]

lemma dataA_valid : dataA.Valid :=
  SData.valid_of_validB (by decide +kernel) (U := certAU) (V := certAV) (by decide +kernel)

lemma holeA : HoleFn hA where
  cont := by unfold hA; fun_prop
  left := by norm_num [hA]
  right := by norm_num [hA]
  lt := by
    intro x h1 h2
    show (1 / 16 : ℝ) - x ^ 2 < 1 - x ^ 2
    linarith

lemma twoA : TwoSheet XA hA 6 7 uA lA where
  up :=
    { apex := by simp [XA]
      mono := Fin.strictMono_iff_lt_succ.2 (by
        intro i
        fin_cases i <;> simp [XA, uA] <;> norm_num)
      left := by simp [XA, uA]
      right := by
        show XA (uA 4) = 1
        simp [XA, uA]
      ne := by decide }
  lo :=
    { apex := by simp [XA]
      mono := Fin.strictMono_iff_lt_succ.2 (by
        intro i
        fin_cases i <;> simp [XA, lA] <;> norm_num)
      left := by simp [XA, lA]
      right := by
        show XA (lA 4) = 1
        simp [XA, lA]
      ne := by decide }
  hole := holeA
  ne := by decide
  pos := by
    intro k
    fin_cases k <;> simp [XA, uA, lA]
  ub := by decide
  la := by decide
  node := by
    intro k hk
    fin_cases k
    · simp [hA, XA, uA]; norm_num
    · simp [hA, XA, uA]; norm_num
    · exact absurd hk (by decide)
    · simp [hA, XA, uA]; norm_num
    · simp [hA, XA, uA]; norm_num
  seam := by
    intro i h1 h2 x hx1 hx2
    fin_cases i
    · simp [XA, uA] at hx1 hx2
      show (1 / 16 : ℝ) - x ^ 2 ≤ 0
      nlinarith
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · simp [XA, uA] at hx1 hx2
      show (1 / 16 : ℝ) - x ^ 2 ≤ 0
      nlinarith
  zero := by
    intro i x hx1 hx2 hz
    have hz' : (1 / 16 : ℝ) - x ^ 2 ≤ 0 := hz
    fin_cases i
    · exact Or.inl ⟨by decide, by decide⟩
    · simp [XA, uA] at hx1 hx2
      refine Or.inr (Or.inl ⟨?_, by decide⟩)
      simp [XA, uA]
      nlinarith
    · simp [XA, uA] at hx1 hx2
      refine Or.inr (Or.inr ⟨?_, by decide⟩)
      simp [XA, uA]
      nlinarith
    · exact Or.inl ⟨by decide, by decide⟩

lemma modelA (z : ℂ) : z ∈ modelSurface 2 ↔ z ∈ modelH hA := by
  show (‖z‖ ≤ 1 ∧ ∀ j : Fin 2, (j : ℕ) ≠ 0 → modelRadius 2 ≤ ‖z - modelCentre 2 j‖) ↔
    (z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ (1 / 16 : ℝ) - z.re ^ 2 ≤ z.im ^ 2)
  have hc : modelCentre 2 1 = 0 := by simp [modelCentre]
  have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
  have h1 : (∀ j : Fin 2, (j : ℕ) ≠ 0 → modelRadius 2 ≤ ‖z - modelCentre 2 j‖) ↔
      (1 / 4 : ℝ) ≤ ‖z‖ := by
    constructor
    · intro h
      have := h 1 (by decide)
      rwa [hc, hr, sub_zero] at this
    · intro h j hj
      fin_cases j
      · exact absurd rfl hj
      · show modelRadius 2 ≤ ‖z - modelCentre 2 1‖
        rwa [hc, hr, sub_zero]
  rw [h1, norm_le_iff_sq z zero_le_one, le_norm_iff_sq z (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a1, a2⟩
    exact ⟨by linarith, by linarith⟩

lemma hFA (a : ℝ) (h1 : -1 ≤ a) (h2 : a ≤ 1) : fH hA (0 + 1 / 4 * a) = 1 / 4 * gU a := by
  apply fH_scaled (by norm_num)
  show max 0 ((1 / 16 : ℝ) - (0 + 1 / 4 * a) ^ 2) = (1 / 4) ^ 2 * (1 - a ^ 2)
  rw [max_eq_right (by nlinarith)]
  ring

def packA : StdPack 2 :=
  ⟨dataA, XA, hA, 4, uA, lA, dataA_valid, twoA, fun y => mem_space_fanTris 6 7 uA lA y, modelA,
    (by
      intro j ξ
      fin_cases j
      · have h0 : dataA.cyc 0 = ![uA (Fin.last 4), 6, uA 0, 7] := by decide
        show PsiD XA hA 6 7 uA (paramV (dataA.cyc 0) (ξ : Fin 3 →₀ ℝ)) = _
        rw [h0, outer_param twoA (by decide) (by decide) (circ_mem_B2 ξ)]
        rfl
      · have h1 : dataA.cyc 1 = ![uA (2 : Fin 4).succ, lA (1 : Fin 4).succ,
            uA (1 : Fin 4).castSucc, uA (1 : Fin 4).succ] := by decide
        show PsiD XA hA 6 7 uA (paramV (dataA.cyc 1) (ξ : Fin 3 →₀ ℝ)) =
          modelParam 2 1 (circEquiv ξ : ℂ)
        rw [h1, hole_param twoA 1 2 (by decide) 0 (1 / 4) (by simp [XA, uA]; norm_num)
          (by simp [XA, uA]; norm_num) (by simp [XA, uA]) (by decide) (by decide) hFA
          (circ_mem_B2 ξ)]
        have hc : modelCentre 2 1 = 0 := by simp [modelCentre]
        have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
        show _ = modelCentre 2 1 + (modelRadius 2 : ℂ) * conj (circEquiv ξ : ℂ)
        rw [hc, hr]
        show _ = (0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * conj (⟨aC (ξ : Fin 3 →₀ ℝ), circIm (ξ : Fin 3 →₀ ℝ)⟩ : ℂ)
        apply Complex.ext <;> simp)⟩

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate ModularFunctor

namespace GivenExample

noncomputable section


def XP : Fin 12 → ℝ :=
  ![-1, -1 / 2, -1 / 6, 1 / 6, 1 / 2, 1, -1 / 2, -1 / 2, -5 / 12, -5 / 12, 1 / 4, 1 / 4]

def uP : Fin 8 → Fin 12 := ![0, 1, 8, 2, 3, 10, 4, 5]

def lP : Fin 8 → Fin 12 := ![0, 1, 9, 2, 3, 11, 4, 5]

def hP : ℝ → ℝ := fun x => max (1 / 36 - (x + 1 / 3) ^ 2) (1 / 36 - (x - 1 / 3) ^ 2)

def dataP : SData 12 (Fin 3) where
  tris := fanTris 6 7 uP lP
  cyc := ![![5, 6, 0, 7], ![2, 9, 1, 8], ![4, 11, 3, 10]]
  lk := ![(false, [6, 1, 7]), (false, [8, 6, 0, 7, 9]), (false, [8, 6, 3, 7, 9]),
    (false, [10, 6, 2, 7, 11]), (false, [10, 6, 5, 7, 11]), (false, [6, 4, 7]),
    (false, [0, 1, 8, 2, 3, 10, 4, 5]), (false, [0, 1, 9, 2, 3, 11, 4, 5]), (false, [1, 6, 2]),
    (false, [1, 7, 2]), (false, [3, 6, 4]), (false, [3, 7, 4])]

/-- Tables for the crossing numbers on `dataP`. -/
def certPU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(9,10,0,1), (9,10,3,1), (9,10,4,1), (9,10,5,1), (9,10,6,1), (9,10,7,1), (9,10,10,1), (9,10,11,1), (10,9,0,-1), (10,9,3,-1), (10,9,4,-1), (10,9,5,-1), (10,9,6,-1), (10,9,7,-1), (10,9,10,-1), (10,9,11,-1), (12,13,3,-1), (12,13,4,-1), (12,13,10,-1), (12,13,11,-1), (13,12,3,1), (13,12,4,1), (13,12,10,1), (13,12,11,1)]

/-- Tables for the crossing numbers on `dataP`. -/
def certPV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,1,7,-1), (0,1,8,-1), (0,1,9,-1), (1,0,7,1), (1,0,8,1), (1,0,9,1), (1,6,0,1), (1,6,7,1), (1,6,8,1), (1,6,9,1), (1,7,8,1), (1,7,9,1), (2,3,10,-1), (2,3,11,-1), (2,3,12,-1), (2,6,3,-1), (2,6,4,-1), (2,6,5,-1), (2,6,6,-1), (2,6,10,-1), (2,6,11,-1), (2,6,12,-1), (2,6,13,-1), (3,2,10,1), (3,2,11,1), (3,2,12,1), (3,6,4,-1), (3,6,5,-1), (3,6,6,-1), (3,6,13,-1), (3,7,11,1), (3,7,12,1), (4,5,13,-1), (4,6,6,-1), (4,6,13,-1), (5,4,13,1), (6,1,0,-1), (6,1,7,-1), (6,1,8,-1), (6,1,9,-1), (6,2,3,1), (6,2,4,1), (6,2,5,1), (6,2,6,1), (6,2,10,1), (6,2,11,1), (6,2,12,1), (6,2,13,1), (6,3,4,1), (6,3,5,1), (6,3,6,1), (6,3,13,1), (6,4,6,1), (6,4,13,1), (6,8,2,1), (6,8,3,1), (6,8,4,1), (6,8,5,1), (6,8,6,1), (6,8,10,1), (6,8,11,1), (6,8,12,1), (6,8,13,1), (6,10,5,1), (6,10,6,1), (6,10,13,1), (7,1,8,-1), (7,1,9,-1), (7,3,11,-1), (7,3,12,-1), (7,9,9,-1), (7,11,12,-1), (8,6,2,-1), (8,6,3,-1), (8,6,4,-1), (8,6,5,-1), (8,6,6,-1), (8,6,10,-1), (8,6,11,-1), (8,6,12,-1), (8,6,13,-1), (9,7,9,1), (10,6,5,-1), (10,6,6,-1), (10,6,13,-1), (11,7,12,1)]

lemma dataP_valid : dataP.Valid :=
  SData.valid_of_validB (by decide +kernel) (U := certPU) (V := certPV) (by decide +kernel)

lemma holeP : HoleFn hP where
  cont := by unfold hP; fun_prop
  left := by norm_num [hP]
  right := by norm_num [hP]
  lt := by
    intro x h1 h2
    show max ((1 / 36 : ℝ) - (x + 1 / 3) ^ 2) (1 / 36 - (x - 1 / 3) ^ 2) < 1 - x ^ 2
    exact max_lt (by nlinarith) (by nlinarith)

lemma hP_le {x : ℝ} : hP x ≤ 0 ↔ (1 / 36 : ℝ) ≤ (x + 1 / 3) ^ 2 ∧ (1 / 36 : ℝ) ≤ (x - 1 / 3) ^ 2 := by
  show max ((1 / 36 : ℝ) - (x + 1 / 3) ^ 2) (1 / 36 - (x - 1 / 3) ^ 2) ≤ 0 ↔ _
  rw [max_le_iff, sub_nonpos, sub_nonpos]

lemma twoP : TwoSheet XP hP 6 7 uP lP where
  up :=
    { apex := by simp [XP]
      mono := Fin.strictMono_iff_lt_succ.2 (by
        intro i
        fin_cases i <;> simp [XP, uP] <;> norm_num)
      left := by simp [XP, uP]
      right := by
        show XP (uP 7) = 1
        simp [XP, uP]
      ne := by decide }
  lo :=
    { apex := by simp [XP]
      mono := Fin.strictMono_iff_lt_succ.2 (by
        intro i
        fin_cases i <;> simp [XP, lP] <;> norm_num)
      left := by simp [XP, lP]
      right := by
        show XP (lP 7) = 1
        simp [XP, lP]
      ne := by decide }
  hole := holeP
  ne := by decide
  pos := by
    intro k
    fin_cases k <;> simp [XP, uP, lP]
  ub := by decide
  la := by decide
  node := by
    intro k hk
    rw [hP_le]
    fin_cases k
    · simp [XP, uP]; norm_num
    · simp [XP, uP]; norm_num
    · exact absurd hk (by decide)
    · simp [XP, uP]; norm_num
    · simp [XP, uP]; norm_num
    · exact absurd hk (by decide)
    · simp [XP, uP]; norm_num
    · simp [XP, uP]; norm_num
  seam := by
    intro i h1 h2 x hx1 hx2
    rw [hP_le]
    fin_cases i
    · simp [XP, uP] at hx1 hx2
      constructor <;> nlinarith
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · simp [XP, uP] at hx1 hx2
      constructor <;> nlinarith
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · simp [XP, uP] at hx1 hx2
      constructor <;> nlinarith
  zero := by
    intro i x hx1 hx2 hz
    rw [hP_le] at hz
    obtain ⟨hz1, hz2⟩ := hz
    fin_cases i
    · exact Or.inl ⟨by decide, by decide⟩
    · simp [XP, uP] at hx1 hx2
      refine Or.inr (Or.inl ⟨?_, by decide⟩)
      simp [XP, uP]
      nlinarith
    · simp [XP, uP] at hx1 hx2
      refine Or.inr (Or.inr ⟨?_, by decide⟩)
      simp [XP, uP]
      nlinarith
    · exact Or.inl ⟨by decide, by decide⟩
    · simp [XP, uP] at hx1 hx2
      refine Or.inr (Or.inl ⟨?_, by decide⟩)
      simp [XP, uP]
      nlinarith
    · simp [XP, uP] at hx1 hx2
      refine Or.inr (Or.inr ⟨?_, by decide⟩)
      simp [XP, uP]
      nlinarith
    · exact Or.inl ⟨by decide, by decide⟩

lemma modelP (z : ℂ) : z ∈ modelSurface 3 ↔ z ∈ modelH hP := by
  show (‖z‖ ≤ 1 ∧ ∀ j : Fin 3, (j : ℕ) ≠ 0 → modelRadius 3 ≤ ‖z - modelCentre 3 j‖) ↔
    (z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ hP z.re ≤ z.im ^ 2)
  have hc1 : modelCentre 3 1 = ((-1 / 3 : ℝ) : ℂ) := by
    simp only [modelCentre]; norm_num
  have hc2 : modelCentre 3 2 = ((1 / 3 : ℝ) : ℂ) := by
    simp only [modelCentre]; norm_num
  have hr : modelRadius 3 = 1 / 6 := by norm_num [modelRadius]
  have h1 : (∀ j : Fin 3, (j : ℕ) ≠ 0 → modelRadius 3 ≤ ‖z - modelCentre 3 j‖) ↔
      ((1 / 6 : ℝ) ≤ ‖z - ((-1 / 3 : ℝ) : ℂ)‖ ∧ (1 / 6 : ℝ) ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖) := by
    constructor
    · intro h
      have a1 := h 1 (by decide)
      have a2 := h 2 (by decide)
      rw [hc1, hr] at a1
      rw [hc2, hr] at a2
      exact ⟨a1, a2⟩
    · rintro ⟨a1, a2⟩ j hj
      fin_cases j
      · exact absurd rfl hj
      · show modelRadius 3 ≤ ‖z - modelCentre 3 1‖
        rwa [hc1, hr]
      · show modelRadius 3 ≤ ‖z - modelCentre 3 2‖
        rwa [hc2, hr]
  rw [h1, norm_le_iff_sq z zero_le_one, le_norm_iff_sq _ (by norm_num : (0 : ℝ) ≤ 1 / 6),
    le_norm_iff_sq _ (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  show _ ↔ (z.re ^ 2 + z.im ^ 2 ≤ 1 ∧
    max ((1 / 36 : ℝ) - (z.re + 1 / 3) ^ 2) (1 / 36 - (z.re - 1 / 3) ^ 2) ≤ z.im ^ 2)
  rw [max_le_iff]
  constructor
  · rintro ⟨a1, a2, a3⟩
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  · rintro ⟨a1, a2, a3⟩
    exact ⟨by linarith, by nlinarith, by nlinarith⟩

lemma hFP1 (a : ℝ) (h1 : -1 ≤ a) (h2 : a ≤ 1) : fH hP (-1 / 3 + 1 / 6 * a) = 1 / 6 * gU a := by
  apply fH_scaled (by norm_num)
  show max 0 (max ((1 / 36 : ℝ) - (-1 / 3 + 1 / 6 * a + 1 / 3) ^ 2)
    (1 / 36 - (-1 / 3 + 1 / 6 * a - 1 / 3) ^ 2)) = (1 / 6) ^ 2 * (1 - a ^ 2)
  have e1 : max ((1 / 36 : ℝ) - (-1 / 3 + 1 / 6 * a + 1 / 3) ^ 2)
      (1 / 36 - (-1 / 3 + 1 / 6 * a - 1 / 3) ^ 2) = 1 / 36 - (-1 / 3 + 1 / 6 * a + 1 / 3) ^ 2 :=
    max_eq_left (by nlinarith)
  rw [e1, max_eq_right (by nlinarith)]
  ring

lemma hFP2 (a : ℝ) (h1 : -1 ≤ a) (h2 : a ≤ 1) : fH hP (1 / 3 + 1 / 6 * a) = 1 / 6 * gU a := by
  apply fH_scaled (by norm_num)
  show max 0 (max ((1 / 36 : ℝ) - (1 / 3 + 1 / 6 * a + 1 / 3) ^ 2)
    (1 / 36 - (1 / 3 + 1 / 6 * a - 1 / 3) ^ 2)) = (1 / 6) ^ 2 * (1 - a ^ 2)
  have e1 : max ((1 / 36 : ℝ) - (1 / 3 + 1 / 6 * a + 1 / 3) ^ 2)
      (1 / 36 - (1 / 3 + 1 / 6 * a - 1 / 3) ^ 2) = 1 / 36 - (1 / 3 + 1 / 6 * a - 1 / 3) ^ 2 :=
    max_eq_right (by nlinarith)
  rw [e1, max_eq_right (by nlinarith)]
  ring

def packP : StdPack 3 :=
  ⟨dataP, XP, hP, 7, uP, lP, dataP_valid, twoP, fun y => mem_space_fanTris 6 7 uP lP y, modelP,
    (by
      intro j ξ
      have hr : modelRadius 3 = 1 / 6 := by norm_num [modelRadius]
      fin_cases j
      · have h0 : dataP.cyc 0 = ![uP (Fin.last 7), 6, uP 0, 7] := by decide
        show PsiD XP hP 6 7 uP (paramV (dataP.cyc 0) (ξ : Fin 3 →₀ ℝ)) = _
        rw [h0, outer_param twoP (by decide) (by decide) (circ_mem_B2 ξ)]
        rfl
      · have h1 : dataP.cyc 1 = ![uP (2 : Fin 7).succ, lP (1 : Fin 7).succ,
            uP (1 : Fin 7).castSucc, uP (1 : Fin 7).succ] := by decide
        show PsiD XP hP 6 7 uP (paramV (dataP.cyc 1) (ξ : Fin 3 →₀ ℝ)) =
          modelParam 3 1 (circEquiv ξ : ℂ)
        rw [h1, hole_param twoP 1 2 (by decide) (-1 / 3) (1 / 6) (by simp [XP, uP]; norm_num)
          (by simp [XP, uP]; norm_num) (by simp [XP, uP]; norm_num) (by decide) (by decide) hFP1
          (circ_mem_B2 ξ)]
        have hc : modelCentre 3 1 = ((-1 / 3 : ℝ) : ℂ) := by
          simp only [modelCentre]; norm_num
        show _ = modelCentre 3 1 + (modelRadius 3 : ℂ) * conj (circEquiv ξ : ℂ)
        rw [hc, hr]
        show _ = ((-1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) *
          conj (⟨aC (ξ : Fin 3 →₀ ℝ), circIm (ξ : Fin 3 →₀ ℝ)⟩ : ℂ)
        apply Complex.ext <;> simp
      · have h2 : dataP.cyc 2 = ![uP (5 : Fin 7).succ, lP (4 : Fin 7).succ,
            uP (4 : Fin 7).castSucc, uP (4 : Fin 7).succ] := by decide
        show PsiD XP hP 6 7 uP (paramV (dataP.cyc 2) (ξ : Fin 3 →₀ ℝ)) =
          modelParam 3 2 (circEquiv ξ : ℂ)
        rw [h2, hole_param twoP 4 5 (by decide) (1 / 3) (1 / 6) (by simp [XP, uP]; norm_num)
          (by simp [XP, uP]; norm_num) (by simp [XP, uP]; norm_num) (by decide) (by decide) hFP2
          (circ_mem_B2 ξ)]
        have hc : modelCentre 3 2 = ((1 / 3 : ℝ) : ℂ) := by
          simp only [modelCentre]; norm_num
        show _ = modelCentre 3 2 + (modelRadius 3 : ℂ) * conj (circEquiv ξ : ℂ)
        rw [hc, hr]
        show _ = ((1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) *
          conj (⟨aC (ξ : Fin 3 →₀ ℝ), circIm (ξ : Fin 3 →₀ ℝ)⟩ : ℂ)
        apply Complex.ext <;> simp)⟩

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

def packs : (t : Fin 3) → StdPack (t.val + 1) := fun t =>
  match t with
  | 0 => packD
  | 1 => packA
  | 2 => packP

def stdS : (t : Fin 3) → StandardSurface (t.val + 1) := fun t => (packs t).std

def sdT (t : Fin 3) : List (Fin 12 × Fin 12 × Fin 12) := (packs t).D.tris

lemma stdS_carrier (t : Fin 3) : (stdS t).carrier = ↥(cplx (sdT t)).space := rfl

lemma stdS_bdry (t : Fin 3) : (stdS t).boundaryIndex = Fin (t.val + 1) := rfl

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section VertexMaps

variable {N M : ℕ}

def vm (φ : Fin N → Fin M) : EN N →ₗ[ℝ] EN M := vlin (fun v : Fin N => v) (fun v => bv (φ v))

lemma vm_bv (φ : Fin N → Fin M) (v : Fin N) : vm φ (bv v) = bv (φ v) :=
  vlin_bv (fun v : Fin N => v) (fun v => bv (φ v)) (fun _ _ h => h) v

lemma vm_apply (φ : Fin N → Fin M) (y : EN N) (w : Fin M) :
    (vm φ y) w = ∑ v, if w = φ v then y v else 0 := by
  classical
  rw [vm, vlin_apply]
  simp [bv_apply]

lemma continuous_vm (φ : Fin N → Fin M) : Continuous (vm φ) :=
  LinearMap.continuous_of_finiteDimensional _

lemma vm_mem_hullSet (φ : Fin N → Fin M) {s : Finset (Fin N)} {y : EN N} (hy : y ∈ hullSet s) :
    vm φ y ∈ hullSet (s.image φ) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun w => ?_, ?_, fun w hw => ?_⟩
  · rw [vm_apply]
    exact Finset.sum_nonneg fun v _ => by split_ifs <;> [exact h1 v; exact le_rfl]
  · simp only [vm_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h2
  · rw [vm_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hwv
    · by_cases hv : v ∈ s
      · exact absurd (hwv ▸ Finset.mem_image_of_mem φ hv) hw
      · exact h3 v hv
    · rfl

def mapTri (φ : Fin N → Fin M) (t : Fin N × Fin N × Fin N) : Fin M × Fin M × Fin M :=
  (φ t.1, φ t.2.1, φ t.2.2)

lemma triSet_mapTri (φ : Fin N → Fin M) (t : Fin N × Fin N × Fin N) :
    triSet (mapTri φ t) = (triSet t).image φ := by
  simp [triSet, mapTri, Finset.image_insert]

lemma tv_mapTri (φ : Fin N → Fin M) (t : Fin N × Fin N × Fin N) (r : Fin 3) :
    tv (mapTri φ t) r = φ (tv t r) := by
  fin_cases r <;> rfl

lemma vm_mem_space {φ : Fin N → Fin M} {T : List (Fin N × Fin N × Fin N)}
    {T' : List (Fin M × Fin M × Fin M)} (hφ : ∀ t ∈ T, mapTri φ t ∈ T') {y : EN N}
    (hy : y ∈ (cplx T).space) : vm φ y ∈ (cplx T').space := by
  obtain ⟨t, ht, hyt⟩ := mem_cplx_space.1 hy
  exact mem_cplx_space.2 ⟨_, hφ t ht, by rw [triSet_mapTri]; exact vm_mem_hullSet φ hyt⟩

lemma vm_paramV (φ : Fin N → Fin M) (c : Fin 4 → Fin N) (ξ : Fin 3 →₀ ℝ) :
    vm φ (paramV c ξ) = paramV (fun i => φ (c i)) ξ := by
  simp only [paramV, map_add, map_smul, vm_bv]

def pb (φ : Fin N → Fin M) : EN M →ₗ[ℝ] EN N := vlin φ (fun v => (bv v : EN N))

lemma pb_apply (φ : Fin N → Fin M) (z : EN M) (v : Fin N) : (pb φ z) v = z (φ v) := by
  classical
  rw [pb, vlin_apply]
  simp [bv_apply]

lemma pb_vm (φ : Fin N → Fin M) (hφ : Function.Injective φ) (y : EN N) : pb φ (vm φ y) = y := by
  classical
  ext v
  rw [pb_apply, vm_apply]
  simp [hφ.eq_iff]

lemma vm_pb_of_mem (φ : Fin N → Fin M) (hφ : Function.Injective φ) {s : Finset (Fin N)}
    {z : EN M} (hz : z ∈ hullSet (s.image φ)) : pb φ z ∈ hullSet s ∧ vm φ (pb φ z) = z := by
  classical
  obtain ⟨h1, h2, h3⟩ := hz
  have hval : vm φ (pb φ z) = z := by
    ext w
    rw [vm_apply]
    simp only [pb_apply]
    by_cases hw : ∃ v, w = φ v
    · obtain ⟨v, rfl⟩ := hw
      simp [hφ.eq_iff]
    · push Not at hw
      rw [Finset.sum_eq_zero (fun v _ => by rw [if_neg (hw v)])]
      symm
      apply h3
      intro hmem
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hmem
      exact hw v hv.symm
  refine ⟨⟨fun v => by rw [pb_apply]; exact h1 _, ?_, fun v hv => ?_⟩, hval⟩
  · have hsum : ∑ w, (vm φ (pb φ z)) w = 1 := by rw [hval]; exact h2
    simp only [vm_apply] at hsum
    rw [Finset.sum_comm] at hsum
    simpa using hsum
  · rw [pb_apply]
    apply h3
    intro hmem
    obtain ⟨v', hv', hvv⟩ := Finset.mem_image.1 hmem
    exact hv (hφ hvv ▸ hv')

end VertexMaps

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

section SMap

variable {N M : ℕ} {ι ι' : Type} {D : SData N ι} {D' : SData M ι'}

def smap (φ : Fin N → Fin M) (hφ : ∀ t ∈ D.tris, mapTri φ t ∈ D'.tris) : C(D.X, D'.X) :=
  ⟨fun y => ⟨vm φ (y : EN N), vm_mem_space hφ y.2⟩,
    Continuous.subtype_mk ((continuous_vm φ).comp continuous_subtype_val) _⟩

lemma smap_param (φ : Fin N → Fin M) (hφ : ∀ t ∈ D.tris, mapTri φ t ∈ D'.tris) (h : D.Valid)
    (h' : D'.Valid) (j : ι) (j' : ι') (hc : ∀ i, φ (D.cyc j i) = D'.cyc j' i) (ξ : stdPLCircle) :
    smap φ hφ (SData.param h j ξ) = SData.param h' j' ξ := by
  apply Subtype.ext
  show vm φ (paramV (D.cyc j) (ξ : Fin 3 →₀ ℝ)) = paramV (D'.cyc j') (ξ : Fin 3 →₀ ℝ)
  rw [vm_paramV]
  congr 1
  funext i
  exact hc i

lemma smap_positive (φ : Fin N → Fin M) (hφ : ∀ t ∈ D.tris, mapTri φ t ∈ D'.tris) (h : D.Valid)
    (h' : D'.Valid) (c₀ : C(stdPLTriangle, (D.toES h).carrier))
    (hc₀ : (D.toES h).IsPositiveChart c₀) :
    (D'.toES h').IsPositiveChart ((smap φ hφ).comp c₀) := by
  obtain ⟨v, hv, hx⟩ := hc₀
  obtain ⟨t, ht, σ, hσ, rfl⟩ := oFun_eq_one h.good h.uniq hv
  refine ⟨fun i => bv (tv (mapTri φ t) (σ i)), ?_, fun x => ?_⟩
  · show oFun D'.tris (fun i => bv (tv (mapTri φ t) (σ i))) = 1
    rw [oFun_tri h'.good h'.uniq (hφ t ht), hσ]
    rfl
  · have h1 : (show D.X from c₀ x).1 = ∑ i, (x : Fin (2 + 1) → ℝ) i • bv (tv t (σ i)) := hx x
    show vm φ (show D.X from c₀ x).1 = ∑ i, (x : Fin (2 + 1) → ℝ) i • bv (tv (mapTri φ t) (σ i))
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, vm_bv, tv_mapTri]

end SMap

lemma realH1_homeo_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Function.Surjective (realH1MapHomeomorph e) := by
  intro y
  refine ⟨realH1MapHomeomorph e.symm y, ?_⟩
  have h := realH1MapHomeomorph_trans e.symm e
  rw [Homeomorph.symm_trans_self, realH1MapHomeomorph_refl] at h
  exact (LinearMap.congr_fun h y).symm


def nQ : Fin 3 → ℕ := ![2, 1, 0]

def sh (b : Fin 3) (v : Fin 12) : Fin 36 := ⟨12 * b.val + v.val, by omega⟩

lemma sh_injective (b : Fin 3) : Function.Injective (sh b) := by
  intro v w h
  have := congrArg Fin.val h
  simp only [sh] at this
  exact Fin.ext (by omega)

lemma sh_ne {b b' : Fin 3} (hb : b ≠ b') (v w : Fin 12) : sh b v ≠ sh b' w := by
  intro h
  have := congrArg Fin.val h
  simp only [sh] at this
  exact hb (Fin.ext (by omega))

def shiftTris (b : Fin 3) (T : List (Fin 12 × Fin 12 × Fin 12)) :
    List (Fin 36 × Fin 36 × Fin 36) := T.map (mapTri (sh b))

def dataQ : SData 36 (Fin 4) where
  tris := shiftTris 0 (sdT 0) ++ shiftTris 1 (sdT 0) ++ shiftTris 2 (sdT 1)
  cyc := ![![5, 6, 0, 7], ![17, 18, 12, 19], ![29, 30, 24, 31], ![26, 33, 25, 32]]
  lk := ![(false, [6, 5, 7]), (false, []), (false, []), (false, []), (false, []),
    (false, [6, 0, 7]), (false, [0, 5]), (false, [0, 5]), (false, []), (false, []), (false, []),
    (false, []),
    (false, [18, 17, 19]), (false, []), (false, []), (false, []), (false, []),
    (false, [18, 12, 19]), (false, [12, 17]), (false, [12, 17]), (false, []), (false, []),
    (false, []), (false, []),
    (false, [30, 25, 31]), (false, [32, 30, 24, 31, 33]), (false, [32, 30, 29, 31, 33]),
    (false, []), (false, []), (false, [30, 26, 31]), (false, [24, 25, 32, 26, 29]),
    (false, [24, 25, 33, 26, 29]), (false, [25, 30, 26]), (false, [25, 31, 26]), (false, []),
    (false, [])]

/-- Tables for the crossing numbers on `dataQ`. -/
def certQU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(10,11,24,1), (10,11,29,1), (10,11,30,1), (10,11,31,1), (11,10,24,-1), (11,10,29,-1), (11,10,30,-1), (11,10,31,-1)]

/-- Tables for the crossing numbers on `dataQ`. -/
def certQV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0,5,0,1), (5,0,0,-1), (12,17,2,1), (17,12,2,-1), (24,25,8,-1), (24,25,9,-1), (24,25,10,-1), (25,24,8,1), (25,24,9,1), (25,24,10,1), (25,30,4,1), (25,30,8,1), (25,30,9,1), (25,30,10,1), (25,31,9,1), (25,31,10,1), (26,29,11,-1), (26,30,7,-1), (26,30,11,-1), (29,26,11,1), (30,25,4,-1), (30,25,8,-1), (30,25,9,-1), (30,25,10,-1), (30,26,7,1), (30,26,11,1), (30,32,6,1), (30,32,7,1), (30,32,11,1), (31,25,9,-1), (31,25,10,-1), (31,33,10,-1), (32,30,6,-1), (32,30,7,-1), (32,30,11,-1), (33,31,10,1)]

lemma dataQ_valid : dataQ.Valid :=
  SData.valid_of_validB (by decide +kernel) (U := certQU) (V := certQV) (by decide +kernel)

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

lemma pb_vm_sh_ne {b b' : Fin 3} (hb : b ≠ b') (y : EN 12) : pb (sh b) (vm (sh b') y) = 0 := by
  ext v
  rw [pb_apply, vm_apply]
  simp only [PiLp.zero_apply]
  exact Finset.sum_eq_zero fun w _ => if_neg (sh_ne hb v w)

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section


def nu (v : Fin 36) : Fin 36 :=
  if v = 0 then 25 else if v = 5 then 26 else if v = 6 then 32 else if v = 7 then 33 else v

def dataZ : SData 36 (Fin 2) where
  tris := dataQ.tris.map (mapTri nu)
  cyc := ![![17, 18, 12, 19], ![29, 30, 24, 31]]
  lk := ![(false, []), (false, []), (false, []), (false, []), (false, []),
    (false, []), (false, []), (false, []), (false, []), (false, []), (false, []),
    (false, []),
    (false, [18, 17, 19]), (false, []), (false, []), (false, []), (false, []),
    (false, [18, 12, 19]), (false, [12, 17]), (false, [12, 17]), (false, []), (false, []),
    (false, []), (false, []),
    (false, [30, 25, 31]), (true, [24, 30, 32, 26, 33, 31]), (true, [29, 30, 32, 25, 33, 31]),
    (false, []), (false, []), (false, [30, 26, 31]), (false, [24, 25, 32, 26, 29]),
    (false, [24, 25, 33, 26, 29]), (true, [25, 30, 26]), (true, [25, 31, 26]), (false, []),
    (false, [])]

/-- Tables for the crossing numbers on `dataZ`. -/
def certZU : List (ℕ × ℕ × ℕ × ℤ) :=
  [(5,6,32,1), (6,5,32,-1), (8,9,24,1), (8,9,26,1), (8,9,29,1), (8,9,30,1), (8,9,31,1), (8,9,32,1), (8,9,33,1), (9,8,24,-1), (9,8,26,-1), (9,8,29,-1), (9,8,30,-1), (9,8,31,-1), (9,8,32,-1), (9,8,33,-1), (9,10,33,-1), (10,9,33,1), (10,11,26,-1), (11,10,26,1)]

/-- Tables for the crossing numbers on `dataZ`. -/
def certZV : List (ℕ × ℕ × ℕ × ℤ) :=
  [(12,17,2,1), (17,12,2,-1), (24,25,8,-1), (25,24,8,1), (25,26,0,1), (25,26,4,1), (25,26,5,1), (25,26,6,1), (25,26,7,1), (25,26,8,1), (25,26,11,1), (25,30,4,1), (25,30,8,1), (25,32,4,1), (25,32,5,1), (25,32,8,1), (25,33,9,-1), (26,25,0,-1), (26,25,4,-1), (26,25,5,-1), (26,25,6,-1), (26,25,7,-1), (26,25,8,-1), (26,25,11,-1), (26,29,11,-1), (26,30,7,-1), (26,30,11,-1), (26,32,6,-1), (26,32,7,-1), (26,32,11,-1), (26,33,10,1), (29,26,11,1), (30,25,4,-1), (30,25,8,-1), (30,26,7,1), (30,26,11,1), (32,25,4,-1), (32,25,5,-1), (32,25,8,-1), (32,26,6,1), (32,26,7,1), (32,26,11,1), (33,25,9,1), (33,26,10,-1)]

lemma dataZ_valid : dataZ.Valid :=
  SData.valid_of_validB (by decide +kernel) (U := certZU) (V := certZV) (by decide +kernel)

lemma nu_tris : ∀ t ∈ dataQ.tris, mapTri nu t ∈ dataZ.tris := fun _ ht => List.mem_map_of_mem ht

def piQZ : C(dataQ.X, dataZ.X) := smap nu nu_tris

lemma piQZ_coe (x : dataQ.X) : ((piQZ x : dataZ.X) : EN 36) = vm nu (x : EN 36) := rfl

def tauQ : Equiv.Perm (Fin 4) := Equiv.swap 0 3

lemma paramV_swap12 {N : ℕ} (c : Fin 4 → Fin N) (ξ : Fin 3 →₀ ℝ) :
    paramV c (swap12 ξ) = paramV ![c 0, c 3, c 2, c 1] ξ := by
  simp only [paramV, swap12, mk3_zero, mk3_one, mk3_two]
  show _ = ξ 0 • bv (c 0) + max (ξ 1 - ξ 2) 0 • bv (c 3) + (2 * min (ξ 1) (ξ 2)) • bv (c 2) +
    max (ξ 2 - ξ 1) 0 • bv (c 1)
  rw [min_comm]
  abel

lemma equivMapDomain_swap (s : stdPLCircle) :
    Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ) = swap12 (s : Fin 3 →₀ ℝ) := by
  rw [← reflect_coe]
  show _ = stdPLCircle.reflectLinear (s : Fin (2 + 1) →₀ ℝ)
  rw [stdPLCircle.reflectLinear_apply]

lemma nu_cyc0 : (fun i => nu (dataQ.cyc 0 i)) = ![26, 32, 25, 33] := by decide

lemma nu_cyc3 : (fun i => nu (dataQ.cyc 3 i)) = ![26, 33, 25, 32] := by decide

lemma tauQ_ne (i : Fin 4) (hi : tauQ i ≠ i) : i = 0 ∨ i = 3 := by
  revert i; decide

lemma piQZ_glue (s : stdPLCircle) :
    vm nu (paramV (dataQ.cyc 0) (s : Fin 3 →₀ ℝ)) =
      vm nu (paramV (dataQ.cyc 3) (swap12 (s : Fin 3 →₀ ℝ))) := by
  rw [vm_paramV, vm_paramV, nu_cyc0, nu_cyc3, paramV_swap12]
  rfl

lemma piQZ_rel' (i : Fin 4) (hi : tauQ i ≠ i) (s t : stdPLCircle)
    (hst : (t : Fin 3 →₀ ℝ) = swap12 (s : Fin 3 →₀ ℝ)) :
    vm nu (paramV (dataQ.cyc i) (s : Fin 3 →₀ ℝ)) =
      vm nu (paramV (dataQ.cyc (tauQ i)) (t : Fin 3 →₀ ℝ)) := by
  have e0 : tauQ 0 = 3 := by decide
  have e3 : tauQ 3 = 0 := by decide
  rcases tauQ_ne i hi with rfl | rfl
  · rw [e0, hst]
    exact piQZ_glue s
  · have h1 := piQZ_glue t
    rw [hst, swap12_swap12] at h1
    rw [e3, hst]
    exact h1.symm

set_option maxRecDepth 8000 in
lemma piQZ_rel (x y : dataQ.X) (h : (dataQ.toES dataQ_valid).GluingRel tauQ x y) :
    piQZ x = piQZ y := by
  obtain ⟨i, hi, s, t, hst, rfl, rfl⟩ := h
  rw [equivMapDomain_swap] at hst
  exact Subtype.ext (piQZ_rel' i hi.1 s t hst)

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

def inB0 (x : EN 36) : Prop := ∀ v : Fin 36, 12 ≤ v.val → x v = 0

def outB0 (x : EN 36) : Prop := ∀ v : Fin 36, v.val < 12 → x v = 0

def blockB : Bool := dataQ.tris.all fun t =>
  (decide (t.1.val < 12) && decide (t.2.1.val < 12) && decide (t.2.2.val < 12)) ||
    (decide (12 ≤ t.1.val) && decide (12 ≤ t.2.1.val) && decide (12 ≤ t.2.2.val))

lemma blockB_eq : blockB = true := by decide +kernel

lemma blockFact : ∀ t ∈ dataQ.tris, (t.1.val < 12 ∧ t.2.1.val < 12 ∧ t.2.2.val < 12) ∨
    (12 ≤ t.1.val ∧ 12 ≤ t.2.1.val ∧ 12 ≤ t.2.2.val) := by
  have h := blockB_eq
  simp only [blockB, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro t ht
  rcases h t ht with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

lemma nu_ge : ∀ v : Fin 36, 12 ≤ v.val → nu v = v := by decide +kernel

lemma nu_inj0 : ∀ v w : Fin 36, v.val < 12 → w.val < 12 → nu v = nu w → v = w := by decide +kernel

def edgeB : Bool := dataQ.tris.all fun t => dataQ.tris.all fun t' =>
  !(decide (t.1.val < 12)) || !(decide (12 ≤ t'.1.val)) || (List.finRange 4).any fun i =>
    (!(decide (inTri (nu t.1) t')) ||
      (decide (nu t.1 = dataQ.cyc 3 i) || decide (nu t.1 = dataQ.cyc 3 (i + 1)))) &&
    (!(decide (inTri (nu t.2.1) t')) ||
      (decide (nu t.2.1 = dataQ.cyc 3 i) || decide (nu t.2.1 = dataQ.cyc 3 (i + 1)))) &&
    (!(decide (inTri (nu t.2.2) t')) ||
      (decide (nu t.2.2 = dataQ.cyc 3 i) || decide (nu t.2.2 = dataQ.cyc 3 (i + 1))))

lemma edgeB_eq : edgeB = true := by decide +kernel

lemma edgeFact : ∀ t ∈ dataQ.tris, ∀ t' ∈ dataQ.tris, t.1.val < 12 → 12 ≤ t'.1.val →
    ∃ i : Fin 4, (inTri (nu t.1) t' → (nu t.1 = dataQ.cyc 3 i ∨ nu t.1 = dataQ.cyc 3 (i + 1))) ∧
      (inTri (nu t.2.1) t' → (nu t.2.1 = dataQ.cyc 3 i ∨ nu t.2.1 = dataQ.cyc 3 (i + 1))) ∧
      (inTri (nu t.2.2) t' → (nu t.2.2 = dataQ.cyc 3 i ∨ nu t.2.2 = dataQ.cyc 3 (i + 1))) := by
  have h := edgeB_eq
  simp only [edgeB, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
    true_and] at h
  intro t ht t' ht' h1 h2
  rcases h t ht t' ht' with (h3 | h3) | ⟨i, ⟨⟨a1, a2⟩, a3⟩⟩
  · exact absurd h1 h3
  · exact absurd h2 h3
  · refine ⟨i, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rcases a1 with a1 | a1
      · exact absurd hm a1
      · exact a1
    · rcases a2 with a2 | a2
      · exact absurd hm a2
      · exact a2
    · rcases a3 with a3 | a3
      · exact absurd hm a3
      · exact a3

lemma hull_block {t : Fin 36 × Fin 36 × Fin 36} (ht : t ∈ dataQ.tris) {x : EN 36}
    (hx : x ∈ hullSet (triSet t)) :
    (t.1.val < 12 ∧ inB0 x) ∨ (12 ≤ t.1.val ∧ outB0 x) := by
  rcases blockFact t ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1, fun v hv => hx.2.2 v fun hmem => ?_⟩
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨h1, fun v hv => hx.2.2 v fun hmem => ?_⟩
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> omega

lemma vm_nu_out {x : EN 36} (hx : outB0 x) : vm nu x = x := by
  classical
  ext w
  rw [vm_apply]
  have h1 : ∀ v : Fin 36, (if w = nu v then x v else 0) = if w = v then x v else 0 := by
    intro v
    by_cases hv : v.val < 12
    · rw [hx v hv]; simp
    · rw [nu_ge v (by omega)]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma vm_nu_in {x : EN 36} (hx : inB0 x) (v : Fin 36) (hv : v.val < 12) :
    (vm nu x) (nu v) = x v := by
  classical
  rw [vm_apply]
  have h1 : ∀ v' : Fin 36, (if nu v = nu v' then x v' else 0) = if v = v' then x v' else 0 := by
    intro v'
    by_cases hv' : v'.val < 12
    · by_cases hvv : v = v'
      · rw [if_pos hvv, if_pos (by rw [hvv])]
      · rw [if_neg hvv, if_neg (fun h => hvv (nu_inj0 v v' hv hv' h))]
    · rw [hx v' (by omega)]; simp
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma vm_nu_inj_in {x x' : EN 36} (hx : inB0 x) (hx' : inB0 x') (h : vm nu x = vm nu x') :
    x = x' := by
  ext v
  by_cases hv : v.val < 12
  · rw [← vm_nu_in hx v hv, ← vm_nu_in hx' v hv, h]
  · rw [hx v (by omega), hx' v (by omega)]

lemma paramV_support {N : ℕ} (c : Fin 4 → Fin N) (ξ : Fin 3 →₀ ℝ) (w : Fin N)
    (hw : ∀ i, w ≠ c i) : (paramV c ξ) w = 0 := by
  simp [paramV, bv_apply, hw]

lemma triple_mem_hullSet {N : ℕ} (a b c : Fin N) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    α • (bv a : EN N) + β • bv b + γ • bv c ∈ hullSet {a, b, c} := by
  have h := (convex_hullSet ({a, b, c} : Finset (Fin N))).sum_mem (t := Finset.univ)
    (w := ![α, β, γ]) (z := ![(bv a : EN N), bv b, bv c])
    (by intro i _; fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_three]; exact hsum)
    (by
      intro i _
      fin_cases i
      · exact bv_mem_hullSet (by simp)
      · exact bv_mem_hullSet (by simp)
      · exact bv_mem_hullSet (by simp))
  rw [Fin.sum_univ_three] at h
  exact h

lemma piQZ_surjective : Function.Surjective piQZ := by
  intro z
  obtain ⟨t', ht', hz⟩ := mem_cplx_space.1 z.2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  obtain ⟨g1, g2, g3⟩ := dataZ_valid.good _ (List.mem_map_of_mem ht)
  have g1' : nu t.1 ≠ nu t.2.1 := g1
  have g2' : nu t.1 ≠ nu t.2.2 := g2
  have g3' : nu t.2.1 ≠ nu t.2.2 := g3
  have hz' : (z : EN 36) ∈ hullSet {nu t.1, nu t.2.1, nu t.2.2} := hz
  obtain ⟨e1, e2, e3, e4, e5⟩ := hullSet_triple g1' g2' g3' hz'
  refine ⟨⟨(z : EN 36) (nu t.1) • bv t.1 + (z : EN 36) (nu t.2.1) • bv t.2.1 +
    (z : EN 36) (nu t.2.2) • bv t.2.2, mem_cplx_space.2 ⟨t, ht,
      triple_mem_hullSet _ _ _ e3 e4 e5 e2⟩⟩, Subtype.ext ?_⟩
  show vm nu _ = (z : EN 36)
  rw [map_add, map_add, map_smul, map_smul, map_smul, vm_bv, vm_bv, vm_bv]
  exact e1.symm

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

set_option maxRecDepth 8000 in
lemma cross_rel {x x' : dataQ.X} (hx : inB0 (x : EN 36)) (hx' : outB0 (x' : EN 36))
    (h : vm nu (x : EN 36) = vm nu (x' : EN 36)) :
    (dataQ.toES dataQ_valid).GluingRel tauQ x x' := by
  have hvx' : vm nu (x : EN 36) = (x' : EN 36) := h.trans (vm_nu_out hx')
  obtain ⟨t, ht, hxt⟩ := mem_cplx_space.1 x.2
  obtain ⟨t', ht', hxt'⟩ := mem_cplx_space.1 x'.2
  have hsum : ∑ v, (x : EN 36) v = 1 := hxt.2.1
  have hsum' : ∑ v, (x' : EN 36) v = 1 := hxt'.2.1
  have ht0 : t.1.val < 12 := by
    rcases hull_block ht hxt with h1 | h1
    · exact h1.1
    · exfalso
      have : ∀ v, (x : EN 36) v = 0 := fun v => by
        by_cases hv : v.val < 12
        · exact h1.2 v hv
        · exact hx v (by omega)
      rw [Finset.sum_eq_zero (fun v _ => this v)] at hsum
      exact zero_ne_one hsum
  have ht0' : 12 ≤ t'.1.val := by
    rcases hull_block ht' hxt' with h1 | h1
    · exfalso
      have : ∀ v, (x' : EN 36) v = 0 := fun v => by
        by_cases hv : v.val < 12
        · exact hx' v hv
        · exact h1.2 v (by omega)
      rw [Finset.sum_eq_zero (fun v _ => this v)] at hsum'
      exact zero_ne_one hsum'
    · exact h1.1
  obtain ⟨i, e1, e2, e3⟩ := edgeFact t ht t' ht' ht0 ht0'
  have himg : (x' : EN 36) ∈ hullSet ((triSet t).image nu) := by
    rw [← hvx']; exact vm_mem_hullSet nu hxt
  have hedge : (x' : EN 36) ∈ hullSet {dataQ.cyc 3 i, dataQ.cyc 3 (i + 1)} := by
    refine ⟨hxt'.1, hxt'.2.1, fun w hw => ?_⟩
    by_contra hne
    have hw1 : w ∈ (triSet t).image nu := by
      by_contra hn; exact hne (himg.2.2 w hn)
    have hw2 : inTri w t' := by
      rw [inTri_iff]
      by_contra hn; exact hne (hxt'.2.2 w hn)
    apply hw
    simp only [triSet, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton] at hw1 ⊢
    rcases hw1 with rfl | rfl | rfl
    · exact e1 hw2
    · exact e2 hw2
    · exact e3 hw2
  obtain ⟨ξ, hξ, hξx⟩ := edge_sub_range (dataQ.cyc 3) (dataQ_valid.bdry.inj 3) i hedge
  have hξ' : ξ ∈ (stdSimplexBoundary 2).space := stdSimplexBoundary2_space ▸ hξ
  have hsw : swap12 ξ ∈ (stdSimplexBoundary 2).space :=
    stdSimplexBoundary2_space ▸ swap12_mem hξ
  have e0 : tauQ 0 = 3 := by decide
  refine ⟨(0 : Fin 4), ⟨(show tauQ (0 : Fin 4) ≠ 0 by decide), (show tauQ (tauQ (0 : Fin 4)) = 0 by decide)⟩,
    ⟨swap12 ξ, hsw⟩, ⟨ξ, hξ'⟩, ?_, ?_, ?_⟩
  · rw [equivMapDomain_swap]
    exact (swap12_swap12 ξ).symm
  · apply Subtype.ext
    show (x : EN 36) = paramV (dataQ.cyc 0) (swap12 ξ)
    apply vm_nu_inj_in hx
    · intro v hv
      apply paramV_support
      have : ∀ i : Fin 4, ∀ v : Fin 36, 12 ≤ v.val → v ≠ dataQ.cyc 0 i := by decide +kernel
      exact fun i => this i v hv
    · have h1 := piQZ_glue ⟨swap12 ξ, hsw⟩
      rw [hvx']
      show (x' : EN 36) = vm nu (paramV (dataQ.cyc 0) (swap12 ξ))
      rw [h1]
      show (x' : EN 36) = vm nu (paramV (dataQ.cyc 3) (swap12 (swap12 ξ)))
      rw [swap12_swap12, hξx]
      exact (vm_nu_out hx').symm
  · have key : ∀ j : Fin 4, j = 3 → (x' : EN 36) = paramV (dataQ.cyc j) ξ := by
      rintro _ rfl; exact hξx.symm
    exact Subtype.ext (key (tauQ 0) e0)

instance : CompactSpace (dataQ.toES dataQ_valid).carrier := inferInstanceAs (CompactSpace dataQ.X)

set_option maxRecDepth 8000 in
def gluedMap : (dataQ.toES dataQ_valid).GluedSpace tauQ → dataZ.X := Quot.lift piQZ piQZ_rel

set_option maxRecDepth 8000 in
lemma gluedMap_bijective : Function.Bijective gluedMap := by
  constructor
  · intro q q' h
    induction q using Quot.ind with | _ x => ?_
    induction q' using Quot.ind with | _ x' => ?_
    have h' : vm nu (show dataQ.X from x).1 = vm nu (show dataQ.X from x').1 :=
      congrArg Subtype.val h
    obtain ⟨t, ht, hxt⟩ := mem_cplx_space.1 (show dataQ.X from x).2
    obtain ⟨t', ht', hxt'⟩ := mem_cplx_space.1 (show dataQ.X from x').2
    rcases hull_block ht hxt with ⟨-, hb⟩ | ⟨-, hb⟩ <;>
      rcases hull_block ht' hxt' with ⟨-, hb'⟩ | ⟨-, hb'⟩
    · exact congrArg _ (Subtype.ext (vm_nu_inj_in hb hb' h'))
    · exact Quot.sound (cross_rel hb hb' h')
    · exact (Quot.sound (cross_rel hb' hb h'.symm)).symm
    · rw [vm_nu_out hb, vm_nu_out hb'] at h'
      exact congrArg _ (Subtype.ext h')
  · intro z
    obtain ⟨x, hx⟩ := piQZ_surjective z
    exact ⟨Quot.mk _ x, hx⟩

def gluedHomeo : (dataQ.toES dataQ_valid).GluedSpace tauQ ≃ₜ dataZ.X :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective gluedMap gluedMap_bijective)
    (continuous_quot_lift _ piQZ.continuous)

lemma gluedHomeo_mk (x : dataQ.X) : gluedHomeo (Quot.mk _ x) = piQZ x := rfl

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

section Isotopy

lemma chart_injective {N : ℕ} {ι : Type} {D : SData N ι} (h : D.Valid)
    (c : C(stdPLTriangle, (D.toES h).carrier)) (hc : (D.toES h).IsPositiveChart c) :
    Function.Injective c := by
  classical
  obtain ⟨v, hv, hx⟩ := hc
  obtain ⟨t, ht, σ, -, rfl⟩ := oFun_eq_one h.good h.uniq hv
  have hinj : Function.Injective fun i => tv t (σ i) :=
    (tv_injective (h.good t ht)).comp σ.injective
  intro x x' hxx
  have e : ∑ i, (x : Fin (2 + 1) → ℝ) i • (bv (tv t (σ i)) : EN N) =
      ∑ i, (x' : Fin (2 + 1) → ℝ) i • (bv (tv t (σ i)) : EN N) := by
    have h1 := hx x
    have h2 := hx x'
    rw [hxx] at h1
    exact h1.symm.trans h2
  have hinj' : ∀ i j, tv t (σ j) = tv t (σ i) ↔ j = i :=
    fun i j => ⟨fun h => hinj h, fun h => by rw [h]⟩
  have key : ∀ (z : stdPLTriangle) (j : Fin (2 + 1)),
      (∑ i, (z : Fin (2 + 1) → ℝ) i • (bv (tv t (σ i)) : EN N)) (tv t (σ j)) =
        (z : Fin (2 + 1) → ℝ) j := by
    intro z j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, bv_apply,
      hinj', smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  apply Subtype.ext
  funext j
  exact ((key x j).symm.trans (by rw [e])).trans (key x' j)

instance : CompactSpace stdPLTriangle := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (2 + 1)))

def homoH (p : stdPLTriangle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    C(unitInterval × stdPLTriangle, stdPLTriangle) :=
  ⟨fun q => ⟨(1 - (s + (q.1 : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
      (s + (q.1 : ℝ) * (1 - s)) • (q.2 : Fin (2 + 1) → ℝ),
      convex_stdSimplex ℝ (Fin (2 + 1)) p.2 q.2.2
        (by nlinarith [q.1.2.1, q.1.2.2]) (by nlinarith [q.1.2.1, q.1.2.2]) (by ring)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

lemma subchart_isotopic {T : Type} [TopologicalSpace T] [T2Space T] (c' : C(stdPLTriangle, T))
    (hinj : Function.Injective c') (c : C(stdPLTriangle, T)) (p : stdPLTriangle) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hc : ∀ x y : stdPLTriangle, (y : Fin (2 + 1) → ℝ) =
      (1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ) → c x = c' y) :
    IsotopicThroughEmbeddings c c' := by
  refine ⟨c'.comp (homoH p s hs0 hs1), fun t => ?_, fun x => ?_, fun x => ?_⟩
  · have hcont : Continuous fun x : stdPLTriangle => (c'.comp (homoH p s hs0 hs1)) (t, x) :=
      (c'.comp (homoH p s hs0 hs1)).continuous.comp (Continuous.prodMk_right t)
    refine (hcont.isClosedEmbedding ?_).isEmbedding
    intro x x' hxx
    have h1 := congrArg Subtype.val (hinj hxx)
    have hpos : 0 < s + (t : ℝ) * (1 - s) := by nlinarith [t.2.1, t.2.2]
    have h2 : (s + (t : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) =
        (s + (t : ℝ) * (1 - s)) • (x' : Fin (2 + 1) → ℝ) := add_left_cancel h1
    exact Subtype.ext (smul_right_injective _ hpos.ne' h2)
  · refine (hc x _ ?_).symm
    show (1 - (s + ((0 : unitInterval) : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
      (s + ((0 : unitInterval) : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) = _
    simp
  · show c' (homoH p s hs0 hs1 (1, x)) = c' x
    congr 1
    apply Subtype.ext
    show (1 - (s + ((1 : unitInterval) : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
      (s + ((1 : unitInterval) : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) = x
    simp

end Isotopy

section Collapse

variable {N : ℕ}

def contB (T₀ T : List (Fin N × Fin N × Fin N)) (r : Fin N → Fin N) : Bool :=
  T.all fun t => T₀.any fun t' =>
    decide (inTri t.1 t') && decide (inTri t.2.1 t') && decide (inTri t.2.2 t') &&
    decide (inTri (r t.1) t') && decide (inTri (r t.2.1) t') && decide (inTri (r t.2.2) t')

lemma collapse_step {T₀ T : List (Fin N × Fin N × Fin N)} {r : Fin N → Fin N}
    (hc : contB T₀ T r = true) {y : EN N} (hy : ∃ t ∈ T, y ∈ hullSet (triSet t)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • y + b • vm r y ∈ (cplx T₀).space := by
  obtain ⟨t, ht, hyt⟩ := hy
  simp only [contB, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨t', ht', ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩ := hc t ht
  refine mem_cplx_space.2 ⟨t', ht', convex_hullSet _ (hullSet_mono ?_ hyt)
    (hullSet_mono ?_ (vm_mem_hullSet r hyt)) ha hb hab⟩
  · intro v hv
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [← inTri_iff]
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro v hv
    simp only [triSet, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rw [← inTri_iff]
    rcases hv with rfl | rfl | rfl <;> assumption

lemma step_mem {T : List (Fin N × Fin N × Fin N)} (r : Fin N → Fin N) {y : EN N}
    (hy : ∃ t ∈ T, y ∈ hullSet (triSet t)) :
    ∃ t ∈ T.map (mapTri r), vm r y ∈ hullSet (triSet t) := by
  obtain ⟨t, ht, hyt⟩ := hy
  exact ⟨mapTri r t, List.mem_map_of_mem ht, by rw [triSet_mapTri]; exact vm_mem_hullSet r hyt⟩

def cmap (T₀ : List (Fin N × Fin N × Fin N)) (L : EN N →ₗ[ℝ] EN N)
    (h : ∀ y ∈ (cplx T₀).space, L y ∈ (cplx T₀).space) :
    C(↥(cplx T₀).space, ↥(cplx T₀).space) :=
  ⟨fun y => ⟨L y, h y y.2⟩, Continuous.subtype_mk
    ((LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val) _⟩

lemma collapse_eq {T₀ T : List (Fin N × Fin N × Fin N)} {r : Fin N → Fin N}
    (hc : contB T₀ T r = true) (L : EN N →ₗ[ℝ] EN N)
    (hL : ∀ y ∈ (cplx T₀).space, ∃ t ∈ T, L y ∈ hullSet (triSet t))
    (h1 : ∀ y ∈ (cplx T₀).space, L y ∈ (cplx T₀).space)
    (h2 : ∀ y ∈ (cplx T₀).space, ((vm r).comp L) y ∈ (cplx T₀).space) :
    realH1Map (cmap T₀ L h1) = realH1Map (cmap T₀ ((vm r).comp L) h2) :=
  realH1Map_eq_of_homotopy (lineHomotopy _ _ fun y t =>
    collapse_step hc (hL y y.2) (sub_nonneg.2 t.2.2) t.2.1 (by ring))

lemma collapse_mem {T₀ T : List (Fin N × Fin N × Fin N)} {r : Fin N → Fin N}
    (hc : contB T₀ T r = true) (L : EN N →ₗ[ℝ] EN N)
    (hL : ∀ y ∈ (cplx T₀).space, ∃ t ∈ T, L y ∈ hullSet (triSet t)) :
    ∀ y ∈ (cplx T₀).space, ((vm r).comp L) y ∈ (cplx T₀).space := by
  intro y hy
  have := collapse_step hc (hL y hy) (le_refl 0) zero_le_one (zero_add 1)
  simpa using this

lemma collapse_chain {T₀ T : List (Fin N × Fin N × Fin N)} {r : Fin N → Fin N}
    (hc : contB T₀ T r = true) (L : EN N →ₗ[ℝ] EN N)
    (hL : ∀ y ∈ (cplx T₀).space, ∃ t ∈ T, L y ∈ hullSet (triSet t))
    (h1 : ∀ y ∈ (cplx T₀).space, L y ∈ (cplx T₀).space) :
    ∃ h2 : ∀ y ∈ (cplx T₀).space, ((vm r).comp L) y ∈ (cplx T₀).space,
      realH1Map (cmap T₀ L h1) = realH1Map (cmap T₀ ((vm r).comp L) h2) ∧
      ∀ y ∈ (cplx T₀).space, ∃ t ∈ T.map (mapTri r), ((vm r).comp L) y ∈ hullSet (triSet t) :=
  ⟨collapse_mem hc L hL, collapse_eq hc L hL h1 (collapse_mem hc L hL),
    fun y hy => step_mem r (hL y hy)⟩

end Collapse

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section


def rc1 (v : Fin 36) : Fin 36 :=
  if v = 24 then 25 else if v = 29 then 26 else if v = 18 then 12 else if v = 19 then 12 else v

def rc2 (v : Fin 36) : Fin 36 :=
  if v = 30 then 32 else if v = 31 then 33 else if v = 17 then 12 else v

def rc3 (v : Fin 36) : Fin 36 := if v = 32 then 25 else if v = 33 then 25 else v

def rc4 (v : Fin 36) : Fin 36 := if v = 26 then 25 else v

def TZ1 : List (Fin 36 × Fin 36 × Fin 36) := dataZ.tris.map (mapTri rc1)

def TZ2 : List (Fin 36 × Fin 36 × Fin 36) := TZ1.map (mapTri rc2)

def TZ3 : List (Fin 36 × Fin 36 × Fin 36) := TZ2.map (mapTri rc3)

def TZ4 : List (Fin 36 × Fin 36 × Fin 36) := TZ3.map (mapTri rc4)

lemma cont1 : contB dataZ.tris dataZ.tris rc1 = true := by decide +kernel

lemma cont2 : contB dataZ.tris TZ1 rc2 = true := by decide +kernel

lemma cont3 : contB dataZ.tris TZ2 rc3 = true := by decide +kernel

lemma cont4 : contB dataZ.tris TZ3 rc4 = true := by decide +kernel

lemma finZ : (TZ4.all fun t => decide (t = (25, 25, 25)) || decide (t = (12, 12, 12))) = true := by
  decide +kernel

lemma hullSet_singleton {N : ℕ} {v : Fin N} {y : EN N} (hy : y ∈ hullSet {v}) : y = bv v := by
  obtain ⟨-, h2, h3⟩ := hy
  have h4 : ∀ w, w ≠ v → y w = 0 := fun w hw => h3 w (by simpa using hw)
  have h5 : y v = 1 := by
    rw [← h2]
    symm
    exact Finset.sum_eq_single v (fun w _ hw => h4 w hw) (fun h => absurd (Finset.mem_univ v) h)
  ext w
  by_cases hw : w = v
  · rw [hw, h5, bv_apply, if_pos rfl]
  · rw [h4 w hw, bv_apply, if_neg hw]

lemma bv25_mem : (bv 25 : EN 36) ∈ dataZ.K.space :=
  mem_cplx_space.2 ⟨(32, 25, 26), by decide +kernel, bv_mem_hullSet (by decide)⟩

lemma bv12_mem : (bv 12 : EN 36) ∈ dataZ.K.space :=
  mem_cplx_space.2 ⟨(18, 12, 17), by decide +kernel, bv_mem_hullSet (by decide)⟩

theorem h1Z : Subsingleton (realH1 dataZ.X) := by
  have i0 : ∀ y ∈ (cplx dataZ.tris).space, ∃ t ∈ dataZ.tris,
      (LinearMap.id : EN 36 →ₗ[ℝ] EN 36) y ∈ hullSet (triSet t) :=
    fun y hy => mem_cplx_space.1 hy
  have m0 : ∀ y ∈ (cplx dataZ.tris).space,
      (LinearMap.id : EN 36 →ₗ[ℝ] EN 36) y ∈ (cplx dataZ.tris).space := fun y hy => hy
  obtain ⟨m1, e1, i1⟩ := collapse_chain cont1 LinearMap.id i0 m0
  obtain ⟨m2, e2, i2⟩ := collapse_chain cont2 _ i1 m1
  obtain ⟨m3, e3, i3⟩ := collapse_chain cont3 _ i2 m2
  obtain ⟨m4, e4, i4⟩ := collapse_chain cont4 _ i3 m3
  have hid : realH1Map (cmap dataZ.tris LinearMap.id m0) = LinearMap.id := by
    have : cmap dataZ.tris LinearMap.id m0 = ContinuousMap.id _ := ContinuousMap.ext fun y => rfl
    rw [this, realH1Map_id]
  generalize hL4 : (vm rc4).comp ((vm rc3).comp ((vm rc2).comp ((vm rc1).comp LinearMap.id))) = L4
    at m4 e4 i4
  have hfin : ∀ y ∈ (cplx dataZ.tris).space, L4 y ∈ ({bv 25, bv 12} : Set (EN 36)) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := i4 y hy
    have h1 := finZ
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 t ht with rfl | rfl
    · exact Or.inl (hullSet_singleton (by simpa [triSet] using hyt))
    · exact Or.inr (hullSet_singleton (by simpa [triSet] using hyt))
  let fD : C(dataZ.X, ↥({bv 25, bv 12} : Set (EN 36))) :=
    ⟨fun y => ⟨L4 (y : EN 36), hfin y y.2⟩, Continuous.subtype_mk
      ((LinearMap.continuous_of_finiteDimensional L4).comp continuous_subtype_val) _⟩
  have hg : ∀ d : ↥({bv 25, bv 12} : Set (EN 36)), (d : EN 36) ∈ (cplx dataZ.tris).space := by
    intro d
    rcases d.2 with h | h
    · rw [h]; exact bv25_mem
    · rw [Set.mem_singleton_iff.1 h]; exact bv12_mem
  let gD : C(↥({bv 25, bv 12} : Set (EN 36)), dataZ.X) :=
    ⟨fun d => ⟨(d : EN 36), hg d⟩, Continuous.subtype_mk continuous_subtype_val hg⟩
  have hcomp : gD.comp fD = cmap dataZ.tris L4 m4 := ContinuousMap.ext fun y => rfl
  exact realH1_subsingleton_of_factor _ fD gD
    (by rw [hcomp, ← e4, ← e3, ← e2, ← e1, hid])

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

lemma h1Glued : Subsingleton (realH1 ((dataQ.toES dataQ_valid).GluedSpace tauQ)) := by
  have := h1Z
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : realH1 ((dataQ.toES dataQ_valid).GluedSpace tauQ),
      z = realH1MapHomeomorph gluedHomeo.symm (realH1MapHomeomorph gluedHomeo z) := by
    intro z
    have h := realH1MapHomeomorph_trans gluedHomeo gluedHomeo.symm
    rw [Homeomorph.self_trans_symm, realH1MapHomeomorph_refl] at h
    exact LinearMap.congr_fun h z
  rw [hx x, hx y, Subsingleton.elim (realH1MapHomeomorph gluedHomeo x)
    (realH1MapHomeomorph gluedHomeo y)]

lemma nu_cycZ : ∀ (j : Fin 2) (i : Fin 4),
    nu (dataQ.cyc (![1, 2] j) i) = dataZ.cyc j i := by decide +kernel

lemma tauQ_fix : ∀ j : Fin 2, tauQ ((![1, 2] : Fin 2 → Fin 4) j) = (![1, 2] : Fin 2 → Fin 4) j := by
  decide

lemma tauQ_invol : Function.Involutive tauQ := fun i => Equiv.swap_apply_self 0 3 i

lemma tauQ_moves : ∃ i : Fin 4, tauQ i ≠ i := ⟨0, by decide⟩

end

end GivenExample

end

end Given_e971caa3
