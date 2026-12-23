import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Good open covers of cartesian spaces by open boxes

The open boxes inside a cartesian space are cartesian spaces, an intersection of boxes is a box,
so the boxes of a sieve that contains every small box form a good open cover. For the line the
bounded boxes give a good open cover whose sieve does not contain the identity.

## Main results

* `CartesianSpace.BoxCover.boxes_mem_goodOpenCover`.
* `CartesianSpace.BoxCover.exists_mem_goodOpenCover_not_id`.
-/

open CategoryTheory Topology TopologicalSpace Function
open scoped Manifold ContDiff

noncomputable section

namespace CartesianSpace.BoxCover

/-- Each coordinate of `ℝⁿ` is a smooth function. -/
theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin n) => p i :=
  (contDiff_euclidean (n := ∞)).1 contDiff_id i

/-- A map out of an open subset of `ℝᵐ` that is smooth there in the sense of calculus is smooth
for the manifold structure of the open subset. -/
theorem contMDiff_of_contDiffOn {m n : ℕ} (W : Opens (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hh : ContDiffOn ℝ ∞ h W) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ (fun w : W => h w) := fun w =>
  contMDiffAt_subtype_iff.2
    (contMDiffAt_iff_contDiffAt.2 (hh.contDiffAt (W.isOpen.mem_nhds w.2)))

/-- Calculus data for a diffeomorphism from an open subset `W` of `ℝⁿ` onto `ℝⁿ`: a smooth map
`g` into `W` with a two-sided inverse `h` that is smooth on `W`. -/
theorem nonempty_diffeomorph_of_contDiff {n : ℕ} (W : Opens (EuclideanSpace ℝ (Fin n)))
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiffOn ℝ ∞ h W) (hgW : ∀ x, g x ∈ W) (hhg : ∀ x, h (g x) = x)
    (hgh : ∀ w ∈ W, g (h w) = w) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) W (EuclideanSpace ℝ (Fin n)) ∞) :=
  ⟨{ toFun := fun w => h w
     invFun := fun x => ⟨g x, hgW x⟩
     left_inv := fun w => Subtype.ext (hgh w w.2)
     right_inv := hhg
     contMDiff_toFun := contMDiff_of_contDiffOn W h hh
     contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff W _).1 (contMDiff_iff_contDiff.2 hg) }⟩

/-- `ℝⁿ` itself, the open subset `⊤ ⊆ ℝⁿ`, is diffeomorphic to `ℝⁿ`. -/
theorem nonempty_diffeomorph_top (n : ℕ) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)) ∞) :=
  nonempty_diffeomorph_of_contDiff ⊤ id id contDiff_id contDiff_id.contDiffOn
    (fun _ => trivial) (fun _ => rfl) fun _ _ => rfl

/-- A bounded open interval is diffeomorphic to the line, in calculus terms. -/
theorem exists_contDiff_Ioo {a b : ℝ} (hab : a < b) :
    ∃ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiffOn ℝ ∞ ψ (Set.Ioo a b) ∧
      (∀ t, φ t ∈ Set.Ioo a b) ∧ (∀ t, ψ (φ t) = t) ∧ ∀ s ∈ Set.Ioo a b, φ (ψ s) = s := by
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp (-t) := fun t => by positivity
  refine ⟨fun t => a + (b - a) / (1 + Real.exp (-t)),
    fun s => Real.log (s - a) - Real.log (b - s), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.div (contDiff_const.add
      (Real.contDiff_exp.comp contDiff_neg)) fun t => (hpos t).ne')
  · refine ContDiffOn.sub (ContDiffOn.log (contDiffOn_id.sub contDiffOn_const) ?_)
      (ContDiffOn.log (contDiffOn_const.sub contDiffOn_id) ?_)
    · exact fun s hs => (sub_pos.2 hs.1).ne'
    · exact fun s hs => (sub_pos.2 hs.2).ne'
  · intro t
    have h1 : 0 < (b - a) / (1 + Real.exp (-t)) := div_pos (sub_pos.2 hab) (hpos t)
    have h2 : (b - a) / (1 + Real.exp (-t)) < b - a := by
      rw [div_lt_iff₀ (hpos t)]
      nlinarith [Real.exp_pos (-t), sub_pos.2 hab]
    exact ⟨by linarith, by linarith⟩
  · intro t
    have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
    have he : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : a + (b - a) / (1 + Real.exp (-t)) - a = (b - a) / (1 + Real.exp (-t)) := by ring
    have h2 : b - (a + (b - a) / (1 + Real.exp (-t))) =
        (b - a) / (1 + Real.exp (-t)) * Real.exp (-t) := by
      field_simp
      ring
    have h3 : (b - a) / (1 + Real.exp (-t)) ≠ 0 := div_ne_zero hba (hpos t).ne'
    simp only [h1, h2, Real.log_mul h3 he, Real.log_exp]
    ring
  · intro s hs
    have h1 : 0 < s - a := sub_pos.2 hs.1
    have h2 : 0 < b - s := sub_pos.2 hs.2
    have he : Real.exp (-(Real.log (s - a) - Real.log (b - s))) = (b - s) / (s - a) := by
      rw [neg_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
    simp only [he]
    field_simp
    ring

/-- Open boxes with sides parallel to the axes are open. -/
theorem isOpen_box {n : ℕ} (a b : Fin n → ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin n) | ∀ i, a i < p i ∧ p i < b i} := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (contDiff_coord i).continuous).inter
      (isOpen_lt (contDiff_coord i).continuous continuous_const)

/-- A nonempty open box is diffeomorphic to `ℝⁿ`. -/
theorem nonempty_diffeomorph_box {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n)
      (⟨{p : EuclideanSpace ℝ (Fin n) | ∀ i, a i < p i ∧ p i < b i}, isOpen_box a b⟩ :
        Opens (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) ∞) := by
  choose φ ψ hφ hψ hφm hψφ hφψ using fun i => exists_contDiff_Ioo (hab i)
  refine nonempty_diffeomorph_of_contDiff _ (fun p => WithLp.toLp 2 fun i => φ i (p i))
    (fun q => WithLp.toLp 2 fun i => ψ i (q i)) ?_ ?_ ?_ ?_ ?_
  · exact contDiff_euclidean.2 fun i => (hφ i).comp (contDiff_coord i)
  · refine contDiffOn_euclidean.2 fun i =>
      (hψ i).comp (contDiff_coord i).contDiffOn fun q hq => ?_
    exact hq i
  · intro p i
    exact hφm i (p i)
  · intro p
    ext i
    exact hψφ i (p i)
  · intro q hq
    ext i
    exact hφψ i (q i) (hq i)

/-- A finite intersection of open boxes is an open box (possibly empty). -/
theorem iInter_box {n k : ℕ} (a b : Fin (k + 1) → Fin n → ℝ) :
    ∃ a' b' : Fin n → ℝ, (⋂ j, {p : EuclideanSpace ℝ (Fin n) | ∀ i, a j i < p i ∧ p i < b j i}) =
      {p : EuclideanSpace ℝ (Fin n) | ∀ i, a' i < p i ∧ p i < b' i} := by
  refine ⟨fun i => Finset.univ.sup' Finset.univ_nonempty fun j => a j i,
    fun i => Finset.univ.inf' Finset.univ_nonempty fun j => b j i, ?_⟩
  ext p
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.sup'_lt_iff, Finset.lt_inf'_iff,
    Finset.mem_univ, true_implies]
  exact ⟨fun h i => ⟨fun j => (h j i).1, fun j => (h j i).2⟩,
    fun h j i => ⟨(h i).1 j, (h i).2 j⟩⟩

/-- Morphisms of `Cart` are smooth maps. -/
theorem contMDiff_hom {U V : CartesianSpace} (f : U ⟶ V) :
    ContMDiff (𝓡 U.dim) (𝓡 V.dim) ∞ f := f.2

/-- An open subset `W` of a cartesian space `U` that is diffeomorphic to `ℝⁿ` is an object, and
its inclusion is a morphism of `Cart`: an open embedding and a local diffeomorphism. -/
theorem exists_inclusion (U : CartesianSpace) (W : Opens (EuclideanSpace ℝ (Fin U.dim)))
    (hW : W ≤ U.carrier)
    (d : Nonempty (Diffeomorph (𝓡 U.dim) (𝓡 U.dim) W (EuclideanSpace ℝ (Fin U.dim)) ∞)) :
    ∃ f : (⟨U.dim, W, d⟩ : CartesianSpace) ⟶ U,
      (∀ w, (f w : EuclideanSpace ℝ (Fin U.dim)) = w) ∧ IsOpenEmbedding f ∧
        IsLocalDiffeomorph (𝓡 U.dim) (𝓡 U.dim) ∞ f := by
  classical
  let f : (⟨U.dim, W, d⟩ : CartesianSpace) ⟶ U :=
    ⟨fun w => ⟨w.1, hW w.2⟩, (ContMDiff.subtypeVal_comp_iff U.carrier _).1 contMDiff_subtype_val⟩
  refine ⟨f, fun _ => rfl, ?_, fun w₀ => ?_⟩
  · exact (IsOpenEmbedding.of_comp_iff _ U.carrier.isOpenEmbedding').1 W.isOpenEmbedding'
  · have hT : IsOpen {u : U.carrier | (u : EuclideanSpace ℝ (Fin U.dim)) ∈ W} :=
      W.isOpen.preimage continuous_subtype_val
    refine ⟨{ toFun := f
              invFun := fun u => if h : (u : EuclideanSpace ℝ (Fin U.dim)) ∈ W then ⟨u, h⟩ else w₀
              source := Set.univ
              target := {u : U.carrier | (u : EuclideanSpace ℝ (Fin U.dim)) ∈ W}
              map_source' := fun w _ => w.2
              map_target' := fun _ _ => Set.mem_univ _
              left_inv' := fun w _ => by
                change (if h : (w : EuclideanSpace ℝ (Fin U.dim)) ∈ W then (⟨w, h⟩ : W) else w₀) = w
                rw [dif_pos w.2]
              right_inv' := fun u hu => by
                rw [dif_pos (show (u : EuclideanSpace ℝ (Fin U.dim)) ∈ W from hu)]
                rfl
              open_source := isOpen_univ
              open_target := hT
              contMDiffOn_toFun := (contMDiff_hom f).contMDiffOn
              contMDiffOn_invFun := fun u hu => ?_ }, Set.mem_univ _, fun _ _ => rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    refine contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hT.mem_nhds hu] with z hz
    simp only [Function.comp_apply, dif_pos (show (z : EuclideanSpace ℝ (Fin U.dim)) ∈ W from hz)]

/-- Every nonempty open box inside `U` is (the image of) an object of `Cart` included in `U`. -/
theorem exists_box_inclusion (U : CartesianSpace) (a b : Fin U.dim → ℝ) (hab : ∀ i, a i < b i)
    (hsub : {p : EuclideanSpace ℝ (Fin U.dim) | ∀ i, a i < p i ∧ p i < b i} ⊆ U.carrier) :
    ∃ (V : CartesianSpace) (ι : V ⟶ U)
      (_ : Nonempty (Diffeomorph (𝓡 V.dim) (𝓡 U.dim) V.carrier
        (EuclideanSpace ℝ (Fin U.dim)) ∞)), IsOpenEmbedding ι ∧
      IsLocalDiffeomorph (𝓡 V.dim) (𝓡 U.dim) ∞ ι ∧
      Set.range ι = {u : U.carrier | ∀ i, a i < (u : EuclideanSpace ℝ (Fin U.dim)) i ∧
        (u : EuclideanSpace ℝ (Fin U.dim)) i < b i} := by
  have d := nonempty_diffeomorph_box a b hab
  obtain ⟨ι, hι, hιo, hιl⟩ := exists_inclusion U ⟨_, isOpen_box a b⟩ hsub d
  refine ⟨_, ι, d, hιo, hιl, Set.ext fun u => ⟨?_, fun hu => ⟨⟨u, hu⟩, Subtype.ext (hι _)⟩⟩⟩
  rintro ⟨w, rfl⟩
  intro i
  rw [hι w]
  exact w.2 i

/-- The box-shaped members of a sieve that is full on small boxes form a good open cover: the
family of all open embeddings in the sieve that are local diffeomorphisms onto an open box inside
`U`. -/
theorem boxes_mem_goodOpenCover (U : CartesianSpace) (S : Sieve U)
    (hS : ∀ x : U.carrier, ∃ a b : Fin U.dim → ℝ,
      (∀ i, a i < (x : EuclideanSpace ℝ (Fin U.dim)) i ∧
        (x : EuclideanSpace ℝ (Fin U.dim)) i < b i) ∧
      {p : EuclideanSpace ℝ (Fin U.dim) | ∀ i, a i < p i ∧ p i < b i} ⊆ U.carrier ∧
      ∀ ⦃V : CartesianSpace⦄ (g : V ⟶ U), (∀ v i, a i < (g v : EuclideanSpace ℝ (Fin U.dim)) i ∧
        (g v : EuclideanSpace ℝ (Fin U.dim)) i < b i) → S g) :
    (fun V => {f : V ⟶ U | S f ∧ IsOpenEmbedding f ∧ IsLocalDiffeomorph (𝓡 V.dim) (𝓡 U.dim) ∞ f ∧
      ∃ a b : Fin U.dim → ℝ,
        {p : EuclideanSpace ℝ (Fin U.dim) | ∀ i, a i < p i ∧ p i < b i} ⊆ U.carrier ∧
        Set.range f = {u : U.carrier | ∀ i, a i < (u : EuclideanSpace ℝ (Fin U.dim)) i ∧
          (u : EuclideanSpace ℝ (Fin U.dim)) i < b i}} : Presieve U) ∈ goodOpenCover U := by
  refine ⟨fun V f hf => ⟨hf.2.1, hf.2.2.1⟩, fun x => ?_, fun k V f hf => ?_⟩
  · obtain ⟨a, b, hx, hsub, hS'⟩ := hS x
    obtain ⟨V, ι, -, hιo, hιl, hr⟩ :=
      exists_box_inclusion U a b (fun i => (hx i).1.trans (hx i).2) hsub
    have hxι : x ∈ Set.range ι := by rw [hr]; exact hx
    refine ⟨V, ι, ⟨hS' ι fun v => ?_, hιo, hιl, a, b, hsub, hr⟩, hxι⟩
    have : ι v ∈ Set.range ι := Set.mem_range_self v
    rw [hr] at this
    exact this
  · choose a b hsub hr using fun i => (hf i).2.2.2
    by_cases hne : (⋂ i, Set.range (f i)) = ∅
    · exact Or.inl hne
    right
    obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨a', b', hab'⟩ := iInter_box a b
    have hI : (⋂ i, Set.range (f i)) = {u : U.carrier | ∀ i,
        a' i < (u : EuclideanSpace ℝ (Fin U.dim)) i ∧
          (u : EuclideanSpace ℝ (Fin U.dim)) i < b' i} := by
      ext u
      have h1 : (u ∈ ⋂ i, Set.range (f i)) ↔ (u : EuclideanSpace ℝ (Fin U.dim)) ∈
          ⋂ j, {p : EuclideanSpace ℝ (Fin U.dim) | ∀ i, a j i < p i ∧ p i < b j i} := by
        simp only [Set.mem_iInter, hr]
        exact Iff.rfl
      rw [h1, hab']
      exact Iff.rfl
    have hsub' : {p : EuclideanSpace ℝ (Fin U.dim) | ∀ i, a' i < p i ∧ p i < b' i} ⊆
        U.carrier := by
      rw [← hab']
      exact (Set.iInter_subset _ 0).trans (hsub 0)
    rw [hI] at hu₀ ⊢
    obtain ⟨V', ι, ⟨Φ⟩, hιo, hιl, hr'⟩ :=
      exists_box_inclusion U a' b' (fun i => (hu₀ i).1.trans (hu₀ i).2) hsub'
    refine ⟨ι ∘ Φ.symm, hιo.comp Φ.symm.toHomeomorph.isOpenEmbedding, fun y =>
      IsLocalDiffeomorphAt.comp (hf := Φ.symm.isLocalDiffeomorph y) (hg := hιl (Φ.symm y)), ?_⟩
    rw [Set.range_comp, Function.Surjective.range_eq (f := ⇑Φ.symm)
      fun y => ⟨Φ y, Φ.symm_apply_apply y⟩, Set.image_univ, hr']

/-- The line has a good open cover whose sieve does not contain the identity. -/
theorem exists_mem_goodOpenCover_not_id :
    ∃ (V : CartesianSpace) (R : Presieve V), R ∈ goodOpenCover.coverings V ∧
      ¬ Sieve.generate R (𝟙 V) := by
  let U : CartesianSpace := ⟨1, ⊤, nonempty_diffeomorph_top 1⟩
  let S : Sieve U :=
    { arrows := fun W => {g | ∃ c : ℝ, ∀ w, (g w : EuclideanSpace ℝ (Fin 1)) 0 < c}
      downward_closed := fun {W W'} g ⟨c, hc⟩ h => ⟨c, fun w => hc (h w)⟩ }
  refine ⟨U, _, boxes_mem_goodOpenCover U S (fun x => ?_), ?_⟩
  · refine ⟨fun i => (x : EuclideanSpace ℝ (Fin 1)) i - 1,
      fun i => (x : EuclideanSpace ℝ (Fin 1)) i + 1, fun i => ⟨?_, ?_⟩, fun _ _ => trivial, ?_⟩
    · linarith
    · linarith
    · exact fun W g hg => ⟨_, fun w => (hg w 0).2⟩
  · rintro ⟨W, h, f, ⟨⟨c, hc⟩, -⟩, e⟩
    have key : ∀ u : U.carrier, (u : EuclideanSpace ℝ (Fin 1)) 0 < c := fun u => by
      have hu : f (h u) = u := DFunLike.congr_fun e u
      exact hu ▸ hc (h u)
    exact lt_irrefl c (by simpa using key ⟨WithLp.toLp 2 ![c], trivial⟩)

end CartesianSpace.BoxCover
