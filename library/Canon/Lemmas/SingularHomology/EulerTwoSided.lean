/-
The Euler characteristic of a space cut along a two-sided subspace.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic and cutting along a two-sided subspace

Let a closed subspace `E` of `X` have an open neighbourhood which is a product `E × ℝ`.  Then
`χ(X) + χ(E)` is the Euler characteristic of the complement of `E`, and the same holds in every open
and closed part of `X`.  There is such a neighbourhood when `X` is glued along two collars of `E`.

## Main results

* `AlgebraicTopology.eulerCharacteristic_add_of_twoSided`: the formula.
* `AlgebraicTopology.eulerCharacteristic_add_of_isClopen`: the formula in a part of `X`.
* `AlgebraicTopology.exists_isOpenEmbedding_of_sides`: the neighbourhood in a gluing.
* `AlgebraicTopology.eulerCharacteristic_add_of_sides`: the formula for a gluing.
-/

open Set Function Topology Manifold

noncomputable section

namespace AlgebraicTopology

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- A part of a product neighbourhood over a convex set of numbers has the homology of `E`. -/
private theorem isHomologyFinite_of_convex {h : E × ℝ → X} (hh : IsOpenEmbedding h) {N : ℕ}
    (fE : IsHomologyFinite E N) {S : Set ℝ} (hS : Convex ℝ S) (hne : S.Nonempty) :
    IsHomologyFinite ↥(h '' (univ ×ˢ S)) N ∧
      eulerCharacteristic ↥(h '' (univ ×ˢ S)) = eulerCharacteristic E := by
  have := hS.contractibleSpace hne
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit S
  let e : ContinuousMap.HomotopyEquiv ↥(h '' (univ ×ˢ S)) E :=
    ((hh.isEmbedding.homeomorphImage _).symm.trans
      ((Homeomorph.Set.prod univ S).trans
        ((Homeomorph.Set.univ E).prodCongr (.refl S)))).toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl E).prodCongr u).trans
        (Homeomorph.prodPUnit E).toHomotopyEquiv)
  exact ⟨fE.of_homotopyEquiv e, eulerCharacteristic_eq_of_homotopyEquiv e⟩

/-- **The Euler characteristic of a space cut along a two-sided subspace.** -/
theorem eulerCharacteristic_add_of_twoSided {h : E × ℝ → X} (hh : IsOpenEmbedding h)
    (hcl : IsClosed (range fun e => h (e, 0))) {n m : ℕ} (fE : IsHomologyFinite E n)
    (fU : IsHomologyFinite ↥(range fun e => h (e, 0))ᶜ m) :
    eulerCharacteristic X + eulerCharacteristic E =
      eulerCharacteristic ↥(range fun e => h (e, 0))ᶜ := by
  set U := (range fun e => h (e, 0))ᶜ with hU
  have fE' : IsHomologyFinite E (max n m) := fE.mono (le_max_left _ _)
  have hop : ∀ {S : Set ℝ}, IsOpen S → IsOpen (h '' (univ ×ˢ S)) := fun hS =>
    hh.isOpenMap _ (isOpen_univ.prod hS)
  obtain ⟨f1, h1⟩ := isHomologyFinite_of_convex hh fE' (convex_Ioi (0 : ℝ)) nonempty_Ioi
  obtain ⟨f2, h2⟩ := isHomologyFinite_of_convex hh fE' (convex_Iio (0 : ℝ)) nonempty_Iio
  obtain ⟨f3, h3⟩ := isHomologyFinite_of_convex hh fE' (convex_univ (𝕜 := ℝ)) univ_nonempty
  have hdis : IsEmpty ↥(h '' (univ ×ˢ Ioi (0 : ℝ)) ∩ h '' (univ ×ˢ Iio (0 : ℝ))) := ⟨fun z => by
    obtain ⟨⟨p, hp, hpz⟩, q, hq, hqz⟩ := z.2
    obtain rfl := hh.injective (hpz.trans hqz.symm)
    exact lt_asymm (mem_Ioi.1 hp.2) (mem_Iio.1 hq.2)⟩
  obtain ⟨f4, h4⟩ := f1.union_of_isOpen (hop isOpen_Ioi) (hop isOpen_Iio) f2
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le _))
  rw [eulerCharacteristic_of_isEmpty
    (X := ↥(h '' (univ ×ˢ Ioi (0 : ℝ)) ∩ h '' (univ ×ˢ Iio (0 : ℝ))))] at h4
  have hI : h '' (univ ×ˢ Ioi (0 : ℝ)) ∪ h '' (univ ×ˢ Iio (0 : ℝ)) = U ∩ h '' (univ ×ˢ univ) := by
    rw [← image_union, ← prod_union, Ioi_union_Iio]
    ext x
    constructor
    · rintro ⟨⟨e, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨fun ⟨e', he⟩ => ht (congrArg Prod.snd (hh.injective he)).symm, mem_image_of_mem h
        (mem_prod.2 ⟨mem_univ _, mem_univ _⟩)⟩
    · rintro ⟨hx, ⟨e, t⟩, -, rfl⟩
      exact ⟨(e, t), ⟨mem_univ _, fun ht => hx ⟨e, by rw [show t = 0 from ht]⟩⟩, rfl⟩
  rw [hI] at f4 h4
  obtain ⟨f5, h5⟩ := (fU.mono (le_trans (le_max_right n m) (Nat.le_succ _))).union_of_isOpen
    hcl.isOpen_compl (hop isOpen_univ) (f3.mono (Nat.le_succ _)) f4
  have hX : U ∪ h '' (univ ×ˢ univ) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ U
    · exact .inl hx
    · obtain ⟨e, rfl⟩ := not_not.1 hx
      exact .inr ⟨(e, 0), ⟨mem_univ _, mem_univ _⟩, rfl⟩
  rw [hX, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at h5
  linarith

/-- **The Euler characteristic of an open and closed part cut along a two-sided subspace.** -/
theorem eulerCharacteristic_add_of_isClopen {h : E × ℝ → X} (hh : IsOpenEmbedding h)
    (hcl : IsClosed (range fun e => h (e, 0))) {W : Set X} (hW : IsClopen W) {n m : ℕ}
    (fE : IsHomologyFinite {e | h (e, 0) ∈ W} n)
    (fU : IsHomologyFinite ↥(W \ range fun e => h (e, 0)) m) :
    eulerCharacteristic W + eulerCharacteristic {e | h (e, 0) ∈ W} =
      eulerCharacteristic ↥(W \ range fun e => h (e, 0)) := by
  have h0 : IsOpen {e | h (e, 0) ∈ W} := hW.isOpen.preimage (hh.continuous.comp (by fun_prop))
  let k : {e | h (e, 0) ∈ W} × ℝ → W := fun p => ⟨h (p.1, p.2),
    (isPreconnected_range (hh.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
      (p.1.1, t)))).subset_isClopen hW ⟨_, ⟨0, rfl⟩, p.1.2⟩ ⟨p.2, rfl⟩⟩
  have hk : IsOpenEmbedding k := .of_comp _ hW.isOpen.isOpenEmbedding_subtypeVal
    (hh.comp (h0.isOpenEmbedding_subtypeVal.prodMap .id))
  have hr (x : W) : x ∈ range (fun e => k (e, 0)) ↔ (x : X) ∈ range fun e => h (e, 0) :=
    ⟨fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩,
      fun ⟨e, he⟩ => ⟨⟨e, (congrArg (· ∈ W) he).mpr x.2⟩, Subtype.ext he⟩⟩
  let u : ↥(W \ range fun e => h (e, 0)) ≃ₜ ↥(range fun e => k (e, 0))ᶜ :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, fun h => x.2.2 ((hr _).1 h)⟩
      invFun := fun x => ⟨x.1, x.1.2, fun h => x.2 ((hr _).2 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  rw [eulerCharacteristic_eq_of_homeomorph u]
  exact eulerCharacteristic_add_of_twoSided hk
    (ext hr ▸ hcl.preimage continuous_subtype_val) fE (fU.of_homeomorph u)

variable {A : Type} [TopologicalSpace A] {c : Bool → EuclideanHalfSpace 1 × E → A} {g : A → X}

/-- **The product neighbourhood in a gluing of two ends.**  Let `X` be glued from `A` along the ends
of two disjoint open collars of `E`. -/
theorem exists_isOpenEmbedding_of_sides (hc : ∀ b, IsOpenEmbedding (c b))
    (hdis : Disjoint (range (c false)) (range (c true))) (hg : IsQuotientMap g)
    (h0 : ∀ y, g (c false (halfLineMk 0, y)) = g (c true (halfLineMk 0, y)))
    (hinj : ∀ x x', g x = g x' → x = x' ∨
      ∃ b y, x = c b (halfLineMk 0, y) ∧ x' = c (!b) (halfLineMk 0, y)) :
    ∃ h : E × ℝ → X, IsOpenEmbedding h ∧ ∀ y, h (y, 0) = g (c true (halfLineMk 0, y)) := by
  let h : E × ℝ → X := fun p =>
    if 0 ≤ p.2 then g (c true (halfLineMk p.2, p.1)) else g (c false (halfLineMk (-p.2), p.1))
  have hcont : Continuous h := by
    refine Continuous.if_le (hg.continuous.comp ((hc true).continuous.comp
      ((continuous_halfLineMk.comp continuous_snd).prodMk continuous_fst)))
      (hg.continuous.comp ((hc false).continuous.comp
      ((continuous_halfLineMk.comp continuous_snd.neg).prodMk continuous_fst)))
      continuous_const continuous_snd fun p hp => ?_
    rw [← hp, neg_zero, h0]
  -- the sides of the two collars
  have hb : ∀ {b b' q q'}, c b q = c b' q' → b = b' ∧ q = q' := fun {b b' q q'} e => by
    have hne : b = b' := by
      by_contra hne
      cases b <;> cases b' <;> first
        | exact hne rfl
        | exact disjoint_left.1 hdis ⟨_, e⟩ ⟨_, rfl⟩
        | exact disjoint_left.1 hdis ⟨_, rfl⟩ ⟨_, e⟩
    subst hne
    exact ⟨rfl, (hc b).injective e⟩
  let σ : Bool → EuclideanHalfSpace 1 × E → E × ℝ := fun b q =>
    (q.2, if b then halfLineCoord q.1 else -halfLineCoord q.1)
  have hσ : ∀ b q, h (σ b q) = g (c b q) := by
    rintro (_ | _) ⟨s, y⟩
    · by_cases hs' : 0 ≤ -halfLineCoord s
      · obtain rfl : s = halfLineMk 0 := halfLine_ext (by
          rw [halfLineCoord_mk_of_nonneg le_rfl]
          linarith [halfLineCoord_nonneg s])
        simp [h, σ, h0]
      · simp [h, σ, hs']
    · simp [h, σ, halfLineCoord_nonneg]
  have hσs : ∀ p, ∃ b q, σ b q = p := by
    rintro ⟨y, t⟩
    rcases le_total 0 t with ht | ht
    · exact ⟨true, (halfLineMk t, y), by simp [σ, ht]⟩
    · exact ⟨false, (halfLineMk (-t), y), by simp [σ, ht]⟩
  have key : ∀ p x, h p = g x → ∃ b q, x = c b q ∧ σ b q = p := by
    intro p x e
    obtain ⟨b, q, rfl⟩ := hσs p
    rw [hσ] at e
    rcases hinj _ _ e with h1 | ⟨b', y, h1, h2⟩
    · exact ⟨b, q, h1.symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hb h1
      exact ⟨_, _, h2, by simp [σ]⟩
  refine ⟨h, .of_continuous_injective_isOpenMap hcont (fun p p' e => ?_) fun W hW => ?_,
    fun y => if_pos le_rfl⟩
  · obtain ⟨b, q, rfl⟩ := hσs p'
    obtain ⟨b', q', h1, rfl⟩ := key p (c b q) (e.trans (hσ b q))
    obtain ⟨rfl, rfl⟩ := hb h1
    rfl
  · rw [← hg.isOpen_preimage]
    have : g ⁻¹' (h '' W) = ⋃ b, c b '' (σ b ⁻¹' W) := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨p, hp, e⟩
        obtain ⟨b, q, rfl, rfl⟩ := key p x e
        exact ⟨b, q, hp, rfl⟩
      · rintro ⟨b, q, hq, rfl⟩
        exact ⟨_, hq, hσ b q⟩
    rw [this]
    refine isOpen_iUnion fun b => (hc b).isOpenMap _ (hW.preimage (continuous_snd.prodMk ?_))
    cases b
    · exact (continuous_halfLineCoord.comp continuous_fst).neg
    · exact continuous_halfLineCoord.comp continuous_fst

/-- **The Euler characteristic of a gluing of two ends.**  Let `X` be glued from `A` along the ends
of two disjoint open collars of `E`, which have a closed image. -/
theorem eulerCharacteristic_add_of_sides (hc : ∀ b, IsOpenEmbedding (c b))
    (hdis : Disjoint (range (c false)) (range (c true))) (hg : IsQuotientMap g)
    (hcl : IsClosed (range fun y => g (c true (halfLineMk 0, y))))
    (h0 : ∀ y, g (c false (halfLineMk 0, y)) = g (c true (halfLineMk 0, y)))
    (hinj : ∀ x x', g x = g x' → x = x' ∨
      ∃ b y, x = c b (halfLineMk 0, y) ∧ x' = c (!b) (halfLineMk 0, y))
    {n m : ℕ} (fE : IsHomologyFinite E n)
    (fU : IsHomologyFinite ↥(range fun y => g (c true (halfLineMk 0, y)))ᶜ m) :
    eulerCharacteristic X + eulerCharacteristic E =
      eulerCharacteristic ↥(range fun y => g (c true (halfLineMk 0, y)))ᶜ := by
  obtain ⟨h, hh, hh0⟩ := exists_isOpenEmbedding_of_sides hc hdis hg h0 hinj
  rw [show (fun y => g (c true (halfLineMk 0, y))) = fun y => h (y, 0) from
    funext fun y => (hh0 y).symm] at hcl fU ⊢
  exact eulerCharacteristic_add_of_twoSided hh hcl fE fU

end AlgebraicTopology
