/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ReindexForms
import Canon.MatrixFactorization.Equivariant.Square

/-!
# Pulling back along maps that repeat, permute or forget copies

A map of spaces with a map of the copies of the Borel subgroup, of which nothing is assumed, and a
homomorphism to the strongly acting group of the target carries forms to forms.  On cochains fixed
by the images of the root subgroups in that group it commutes with the total operators, so it pulls
equivariant factorizations back when every constant extends to such a map.  Projections, the
diagonal, exchanges of two copies and evaluation at a frame are all of this kind.

## Main definitions

* `MatrixFactorization.BorelSpace.CopyMap`: such a map.
* `MatrixFactorization.BorelSpace.CopyMap.pullbackObj`: the pullback of a factorization.

## Main results

* `MatrixFactorization.BorelSpace.CopyMap.totalOp_pull`: the compatibility of the total operators.
-/

noncomputable section

namespace MatrixFactorization.BorelSpace

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

/-- A map of spaces with a map of copies and a homomorphism to the strongly acting group. -/
structure CopyMap (S' : BorelSpace G' R₀' n ℓ') (S : BorelSpace G R₀ n ℓ) where
  /-- The map of points. -/
  toFun : S'.Point → S.Point
  /-- The copy of the source that acts as a copy of the target. -/
  copies : Fin ℓ → Fin ℓ'
  /-- The part in the strongly acting group. -/
  groupPart : EquivGroup G' n ℓ' →* G
  groupPart_regular : ∀ a ∈ R₀, (fun h => a (groupPart h)) ∈ equivGroupRing R₀' n ℓ'
  regular : ∀ a ∈ S.ring, (fun z => a (toFun z)) ∈ S'.ring
  map_smul : ∀ (h : EquivGroup G' n ℓ') (z : S'.Point),
    toFun (h • z) = ((groupPart h, fun k => h.2.1 (copies k), h.2.2) : EquivGroup G n ℓ) • toFun z

namespace CopyMap

variable {S' : BorelSpace G' R₀' n ℓ'} {S : BorelSpace G R₀ n ℓ} (φ : CopyMap S' S)

/-- The homomorphism of groups. -/
def groupHom : EquivGroup G' n ℓ' →* EquivGroup G n ℓ where
  toFun h := (φ.groupPart h, fun k => h.2.1 (φ.copies k), h.2.2)
  map_one' := Prod.ext (map_one φ.groupPart) rfl
  map_mul' g h := Prod.ext (map_mul φ.groupPart g h) rfl

/-- The homomorphism of strong groups. -/
def strongHom : StrongGroup G' n ℓ' →* StrongGroup G n ℓ where
  toFun s := (φ.groupPart (strongIncl G' n ℓ' s), fun k => s.2.1 (φ.copies k), s.2.2)
  map_one' := Prod.ext (by simp) rfl
  map_mul' s t := Prod.ext (by simp) rfl

theorem groupHom_strongIncl (s : StrongGroup G' n ℓ') :
    φ.groupHom (strongIncl G' n ℓ' s) = strongIncl G n ℓ (φ.strongHom s) :=
  rfl

theorem toFun_smul (h : EquivGroup G' n ℓ') (z : S'.Point) :
    φ.toFun (h • z) = φ.groupHom h • φ.toFun z :=
  φ.map_smul h z

theorem groupHom_regular {a : EquivGroup G n ℓ → ℂ} (ha : a ∈ equivGroupRing R₀ n ℓ) :
    (fun h => a (φ.groupHom h)) ∈ equivGroupRing R₀' n ℓ' := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact φ.groupPart_regular a ha
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(φ.copies p.1, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(φ.copies p.1, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [groupHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- A representation pulled back. -/
abbrev pullRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    Representation ℂ (EquivGroup G' n ℓ') W :=
  ρ.comp φ.groupHom

theorem isRationalRep_pullRep (hρ : IsRationalRep R₀ ρ) : IsRationalRep R₀' (φ.pullRep ρ) :=
  fun v => comp_mem_regularMaps φ.groupHom (fun _ ha => φ.groupHom_regular ha) (hρ v)

/-- The root of the source that a root of the target goes to. -/
abbrev rootMap (a : Root n ℓ) : Root n ℓ' :=
  a.moveTo (φ.copies a.copy)

/-- Forms on the target carried to the source. -/
abbrev pull :
    (Finset (Root n ℓ) → S.Point → W) →ₗ[ℂ] Finset (Root n ℓ') → S'.Point → W :=
  Forms.reindex φ.rootMap φ.toFun

theorem pull_mem_cochains {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    φ.pull m ∈ S'.cochains W := fun T => by
  rw [show φ.pull m T = ∑ A, Forms.reindexCoeff φ.rootMap A T • fun z => m A (φ.toFun z) from
    funext fun z => by rw [Finset.sum_apply, Forms.reindex_apply]; rfl]
  exact Submodule.sum_mem _ fun A _ =>
    Submodule.smul_mem _ _ (comp_mem_regularMaps φ.toFun φ.regular (hm A))

theorem monomialWeight_rootMap {A : Finset (Root n ℓ)} {T : Finset (Root n ℓ')}
    (h : Forms.reindexCoeff φ.rootMap A T ≠ 0) (s : StrongGroup G' n ℓ') :
    monomialWeight G' T s = monomialWeight G A (φ.strongHom s) := by
  obtain ⟨rfl, hcard⟩ := Forms.eq_image_of_reindexCoeff_ne_zero _ h
  rw [monomialWeight, monomialWeight, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
    Finset.prod_image (Finset.card_image_iff.1 hcard)]
  exact Finset.prod_congr rfl fun _ _ => rfl

/-- Carrying a homogeneous field to the source gives a homogeneous field. -/
theorem isHomogeneous_pull {ρ' : Representation ℂ (EquivGroup G n ℓ) V} {σ : W →ₗ[ℂ] W}
    {σ' : V →ₗ[ℂ] V} {p : ℤ} {f : S.Field W V} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S'.IsHomogeneous (φ.pullRep ρ) σ (φ.pullRep ρ') σ' p (φ.pull f) := by
  have happ : ∀ T z w, φ.pull f T z w =
      ∑ A, Forms.reindexCoeff φ.rootMap A T • f A (φ.toFun z) w := fun T z w => by
    rw [Forms.reindex_apply]
    simp [LinearMap.sum_apply]
  refine ⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩
  · rw [show (fun z => φ.pull f T z w) =
        ∑ A, Forms.reindexCoeff φ.rootMap A T • fun z => f A (φ.toFun z) w from
      funext fun z => by rw [Finset.sum_apply, happ]; rfl]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _
      (comp_mem_regularMaps φ.toFun φ.regular (hf.regular A w))
  · simp only [happ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
    · simp [h]
    · rw [_root_.map_smul, hf.parity, (Forms.eq_image_of_reindexCoeff_ne_zero _ h).2, smul_comm]
  · simp only [happ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
    · simp [h]
    · rw [_root_.map_smul, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp,
        Function.comp_apply, φ.toFun_smul, φ.groupHom_strongIncl, hf.equivariant,
        φ.monomialWeight_rootMap h, smul_comm]
      rfl

/-- The translates of a translate along a root subgroup form a polynomial curve. -/
theorem translate_mem (hρ : IsRationalRep R₀ ρ) (b : Root n ℓ) {y : ℂ → regularMaps S.ring W}
    (hy : y ∈ regularMaps polyRing (regularMaps S.ring W)) :
    (fun t => S.mapRep ρ (rootSubgroup b t) (y t).1) ∈ regularMaps polyRing (S.Point → W) := by
  refine regularMaps_induction (P := fun y : ℂ → regularMaps S.ring W =>
    (fun t => S.mapRep ρ (rootSubgroup b t) (y t).1) ∈ regularMaps polyRing (S.Point → W))
    hy (fun c hc v => ?_) (fun u v hu hv => ?_)
  · have := bilinear_mem_regularMaps (LinearMap.lsmul ℂ (S.Point → W))
      (regularMaps_complex.2 hc) (curve_mem hρ b v.2)
    simpa using this
  · simp only [Pi.add_apply, Submodule.coe_add, map_add]
    exact add_mem hu hv

/-- The same position in some of the copies, as one curve in the group. -/
def diagonalRoot (K : Finset (Fin ℓ)) (r : Root n ℓ') (t : ℂ) : EquivGroup G n ℓ :=
  (1, fun k => if k ∈ K then borelTransvection r.row r.col r.row_lt_col t else 1, 1)

theorem diagonalRoot_insert {K : Finset (Fin ℓ)} {k : Fin ℓ} (hk : k ∉ K) (r : Root n ℓ')
    (t : ℂ) : (diagonalRoot (insert k K) r t : EquivGroup G n ℓ) =
      rootSubgroup (r.moveTo k) t * diagonalRoot K r t := by
  refine Prod.ext (by simp [diagonalRoot, rootSubgroup]) (Prod.ext (funext fun j => ?_)
    (by simp [diagonalRoot, rootSubgroup]))
  by_cases hj : j = k
  · subst hj; simp [diagonalRoot, rootSubgroup, hk]
  · simp [diagonalRoot, rootSubgroup, hj]

theorem diagonalRoot_zero (K : Finset (Fin ℓ)) (r : Root n ℓ') :
    (diagonalRoot K r 0 : EquivGroup G n ℓ) = 1 := by
  induction K using Finset.induction with
  | empty => exact Prod.ext rfl (Prod.ext (funext fun _ => by simp [diagonalRoot]) rfl)
  | insert k K hk ih => rw [diagonalRoot_insert hk, ih, rootSubgroup_zero, one_mul]

/-- The derivative along several copies is the sum of the derivatives along each. -/
theorem curveDeriv_diagonalRoot (hρ : IsRationalRep R₀ ρ) (K : Finset (Fin ℓ)) (r : Root n ℓ')
    {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    (fun t => S.mapRep ρ (diagonalRoot K r t) f) ∈ regularMaps polyRing (S.Point → W) ∧
      curveDeriv (fun t => S.mapRep ρ (diagonalRoot K r t) f) =
        ∑ k ∈ K, S.lie ρ (r.moveTo k) f := by
  induction K using Finset.induction with
  | empty =>
    have e : (fun t => S.mapRep ρ (diagonalRoot ∅ r t) f) = fun _ => f := funext fun t => by
      rw [show (diagonalRoot ∅ r t : EquivGroup G n ℓ) = 1 from
        Prod.ext rfl (Prod.ext (funext fun _ => by simp [diagonalRoot]) rfl), map_one,
        Module.End.one_apply]
    rw [e]
    exact ⟨const_mem_regularMaps _, by rw [curveDeriv_const, Finset.sum_empty]⟩
  | insert k K hk ih =>
    let y : ℂ → regularMaps S.ring W := fun t =>
      ⟨S.mapRep ρ (diagonalRoot K r t) f, mapRep_mem_regularMaps _ hf⟩
    have hy : y ∈ regularMaps polyRing (regularMaps S.ring W) :=
      codRestrict_mem_regularMaps ih.1 _
    have e : (fun t => S.mapRep ρ (diagonalRoot (insert k K) r t) f) =
        fun t => S.mapRep ρ (rootSubgroup (r.moveTo k) t) (y t).1 := funext fun t => by
      rw [diagonalRoot_insert hk, map_mul, Module.End.mul_apply]
    have hy0 : (y 0).1 = f := by
      show S.mapRep ρ (diagonalRoot K r 0) f = f
      rw [diagonalRoot_zero, map_one, Module.End.one_apply]
    refine ⟨e ▸ translate_mem hρ _ hy, ?_⟩
    rw [e, curveDeriv_mapRep hρ _ hy, hy0, Finset.sum_insert hk, ← ih.2]
    exact congrArg _ (curveDeriv_linearMap (regularMaps S.ring W).subtype hy).symm

/-- The element of the strongly acting group under a root of the source. -/
abbrev rootPart (r : Root n ℓ') (t : ℂ) : EquivGroup G n ℓ :=
  (φ.groupPart (rootSubgroup r t), 1, 1)

theorem groupHom_rootSubgroup (r : Root n ℓ') (t : ℂ) :
    φ.groupHom (rootSubgroup r t) =
      diagonalRoot (Finset.univ.filter fun k => φ.copies k = r.copy) r t * φ.rootPart r t := by
  refine Prod.ext (by simp [groupHom, diagonalRoot]) (Prod.ext (funext fun k => ?_)
    (by simp [groupHom, diagonalRoot, rootSubgroup]))
  by_cases hk : φ.copies k = r.copy
  · simp [groupHom, diagonalRoot, rootSubgroup, hk]
  · simp [groupHom, diagonalRoot, rootSubgroup, hk]

/-- A root of the source differentiates a fixed map carried to it as the sum of the roots over
it. -/
theorem lie_pull (hρ : IsRationalRep R₀ ρ) {ρ' : Representation ℂ (EquivGroup G' n ℓ') W}
    (hρρ' : ∀ r t w, ρ' (rootSubgroup r t) w = ρ (φ.groupHom (rootSubgroup r t)) w)
    (r : Root n ℓ') {f : S.Point → W} (hf : f ∈ regularMaps S.ring W)
    (hfix : ∀ t, S.mapRep ρ (φ.rootPart r t) f = f) :
    S'.lie ρ' r (fun z => f (φ.toFun z)) =
      fun z => (∑ a ∈ Finset.univ.filter (fun a => φ.rootMap a = r), S.lie ρ a f) (φ.toFun z) := by
  set K := Finset.univ.filter fun k => φ.copies k = r.copy with hK
  obtain ⟨hc, hd⟩ := curveDeriv_diagonalRoot hρ K r hf
  have e : (fun t => S'.mapRep ρ' (rootSubgroup r t) fun z => f (φ.toFun z)) =
      fun t => LinearMap.funLeft ℂ W φ.toFun (S.mapRep ρ (diagonalRoot K r t) f) := by
    funext t z
    rw [mapRep_apply, φ.toFun_smul, map_inv, hρρ']
    show S.mapRep ρ (φ.groupHom (rootSubgroup r t)) f (φ.toFun z) = _
    rw [φ.groupHom_rootSubgroup, map_mul, Module.End.mul_apply, hfix]
    rfl
  rw [lie, e, curveDeriv_linearMap (LinearMap.funLeft ℂ W φ.toFun) hc, hd]
  funext z
  show (∑ k ∈ K, S.lie ρ (r.moveTo k) f) (φ.toFun z) = _
  refine congrFun (Finset.sum_bij' (fun k _ => r.moveTo k) (fun a _ => a.copy) ?_ ?_ ?_ ?_ ?_) _
  · intro k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Root.ext' (Finset.mem_filter.1 hk).2 rfl rfl⟩
  · intro a ha
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, congrArg Root.copy (Finset.mem_filter.1 ha).2⟩
  · intro k _; rfl
  · intro a ha
    rw [← (Finset.mem_filter.1 ha).2]
  · intro k _; rfl

/-- A form fixed by the images of the root subgroups in the strongly acting group. -/
def IsRootFixed (ρ : Representation ℂ (EquivGroup G n ℓ) W)
    (M : Finset (Root n ℓ) → S.Point → W) : Prop :=
  ∀ (r : Root n ℓ') t T, S.mapRep ρ (φ.rootPart r t) (M T) = M T

theorem isRootFixed_single {f : S.Point → W}
    (hf : ∀ (r : Root n ℓ') t, S.mapRep ρ (φ.rootPart r t) f = f) :
    φ.IsRootFixed ρ (Forms.single ∅ f) := fun r t T => by
  by_cases hT : T = ∅
  · subst hT; rw [Forms.single_apply_self, hf]
  · rw [Forms.single_apply_ne hT, map_zero]

/-- The differential of a fixed cochain carried to the source. -/
theorem ce_pull (hρ : IsRationalRep R₀ ρ) {ρ' : Representation ℂ (EquivGroup G' n ℓ') W}
    (hρ' : IsRationalRep R₀' ρ')
    (hρρ' : ∀ r t w, ρ' (rootSubgroup r t) w = ρ (φ.groupHom (rootSubgroup r t)) w)
    {M : Finset (Root n ℓ) → S.Point → W} (hM : M ∈ S.cochains W) (hfix : φ.IsRootFixed ρ M) :
    S'.ce ρ' (φ.pull M) = φ.pull (S.ce ρ M) := by
  have hsum : ∀ {α : Type} (s : Finset α) (x : α → Finset (Root n ℓ) → S.Point → W),
      (∀ i ∈ s, x i ∈ S.cochains W) →
      (∀ i ∈ s, S'.ce ρ' (φ.pull (x i)) = φ.pull (S.ce ρ (x i))) →
      S'.ce ρ' (φ.pull (∑ i ∈ s, x i)) = φ.pull (S.ce ρ (∑ i ∈ s, x i)) := by
    intro α s x hx he
    classical
    induction s using Finset.induction with
    | empty => simp [ce, ceOn_zero hρ, ceOn_zero hρ']
    | insert i s hi ih =>
      have hi' := hx i (Finset.mem_insert_self i s)
      have hs : ∑ j ∈ s, x j ∈ S.cochains W :=
        Submodule.sum_mem _ fun j hj => hx j (Finset.mem_insert_of_mem hj)
      have hr := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        fun j hj => he j (Finset.mem_insert_of_mem hj)
      have hq := he i (Finset.mem_insert_self i s)
      simp only [ce] at hr hq ⊢
      rw [Finset.sum_insert hi, map_add, ceOn_add hρ' (φ.pull_mem_cochains hi')
        (φ.pull_mem_cochains hs), ceOn_add hρ hi' hs, map_add, hq, hr]
  rw [← Forms.sum_single M]
  refine hsum _ _ (fun A _ => single_mem_cochains _ (hM A)) fun A _ => ?_
  suffices h : ∀ (A : Finset (Root n ℓ)) (f : S.Point → W), f ∈ regularMaps S.ring W →
      (∀ r t, S.mapRep ρ (φ.rootPart r t) f = f) →
      S'.ce ρ' (φ.pull (Forms.single A f)) = φ.pull (S.ce ρ (Forms.single A f)) from
    h A _ (hM A) fun r t => hfix r t A
  intro A
  induction A using Finset.induction with
  | empty =>
    intro f hf hfix
    simp only [ce, pull]
    rw [Forms.reindex_single_empty, ceOn_single_empty, ceOn_single_empty, map_sum]
    simp only [Finset.mem_univ, Finset.filter_true, Forms.reindex_ext, Forms.reindex_single_empty]
    rw [← Finset.sum_fiberwise Finset.univ φ.rootMap]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [φ.lie_pull hρ hρρ' r hf (hfix r)]
    simp only [Finset.sum_apply]
    rw [show (fun z => ∑ a ∈ Finset.univ.filter (fun a => φ.rootMap a = r),
        S.lie ρ a f (φ.toFun z)) = ∑ a ∈ Finset.univ.filter (fun a => φ.rootMap a = r),
          fun z => S.lie ρ a f (φ.toFun z) from funext fun z => by rw [Finset.sum_apply],
      show ∀ g : Root n ℓ → S'.Point → W,
        Forms.ext r (Forms.single ∅ (∑ a ∈ Finset.univ.filter (fun a => φ.rootMap a = r), g a)) =
          ∑ a ∈ Finset.univ.filter (fun a => φ.rootMap a = r), Forms.ext r (Forms.single ∅ (g a))
        from fun g => map_sum (AddMonoidHom.mk'
          (fun f : S'.Point → W => Forms.ext r (Forms.single ∅ f))
          fun f g => by rw [Forms.single_add, Forms.ext_add]) g _]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  | insert a s ha ih =>
    intro f hf hfix
    have hg : Forms.single s (Forms.shuffle {a} s • f) ∈ S.cochains W :=
      single_mem_cochains _ (Submodule.smul_mem _ _ hf)
    have hi := ih (Forms.shuffle {a} s • f) (Submodule.smul_mem _ _ hf) fun r t => by
      rw [_root_.map_smul, hfix]
    simp only [ce, pull] at hi ⊢
    rw [Forms.single_insert ha, Forms.reindex_ext, ceOn_ext hρ a hg,
      ceOn_ext hρ' _ (φ.pull_mem_cochains hg), if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), hi, map_sub, map_neg, map_sum, Forms.reindex_ext]
    simp only [Forms.reindex_ext]

theorem act_pull {σ : W →ₗ[ℂ] W} {τ : V →ₗ[ℂ] V} {σ' : W →ₗ[ℂ] W} {τ' : V →ₗ[ℂ] V}
    (hσ : conjParity σ' τ' = conjParity σ τ) (d : S.Field W V)
    (M : Finset (Root n ℓ) → S.Point → W) :
    S'.act σ' τ' (φ.pull d) (φ.pull M) = φ.pull (S.act σ τ d M) := by
  rw [act, act, Forms.reindex_mul, hσ]

/-- The total operators commute with carrying forms, on fixed cochains. -/
theorem totalOp_pull {F : S.Point → ℂ} (X : MixedFactorization S F)
    {ρ' : Representation ℂ (EquivGroup G' n ℓ') X.carrier} {σ' : X.carrier →ₗ[ℂ] X.carrier}
    (hρ' : IsRationalRep R₀' ρ')
    (hρρ' : ∀ r t w, ρ' (rootSubgroup r t) w = X.rep (φ.groupHom (rootSubgroup r t)) w)
    (hσ : conjParity σ' σ' = conjParity X.sign X.sign)
    {M : Finset (Root n ℓ) → S.Point → X.carrier} (hM : M ∈ S.cochains X.carrier)
    (hfix : φ.IsRootFixed X.rep M) :
    S'.totalOp ρ' σ' (φ.pull X.diff) (φ.pull M) = φ.pull (X.total M) := by
  rw [totalOp, φ.ce_pull X.rational hρ' hρρ' hM hfix, φ.act_pull hσ, ← map_add]
  rfl

/-- Translates by the strongly acting group of a fixed cochain are fixed after the total
operator. -/
theorem isRootFixed_total {F : S.Point → ℂ} (X : MixedFactorization S F)
    {M : Finset (Root n ℓ) → S.Point → X.carrier} (hM : M ∈ S.cochains X.carrier)
    (hfix : φ.IsRootFixed X.rep M) : φ.IsRootFixed X.rep (X.total M) := fun r t T => by
  have hinc : ∀ g : G, (strongIncl G n ℓ ((g, 1, 1) : StrongGroup G n ℓ)) = (g, 1, 1) := fun g =>
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  have hrep : ∀ (m : Finset (Root n ℓ) → S.Point → X.carrier) U,
      S.formRep X.rep (φ.groupPart (rootSubgroup r t), 1, 1) m U =
        S.mapRep X.rep (φ.rootPart r t) (m U) := fun m U => by
    have h1 : monomialWeight G U
        ((φ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n ℓ) = 1 := by
      simp [monomialWeight, rootWeight]
    simp only [formRep, h1, hinc, Units.val_one, one_smul]
  have h : X.total (S.formRep X.rep (φ.groupPart (rootSubgroup r t), 1, 1) M) =
      S.formRep X.rep (φ.groupPart (rootSubgroup r t), 1, 1) (X.total M) := by
    simp only [EquivariantFactorization.total, totalOp, ce, formRep_add,
      ceOn_formRep _ X.rational _ hM, act_formRep _ X.sign_sign X.homogeneous]
    simp
  rw [show S.formRep X.rep (φ.groupPart (rootSubgroup r t), 1, 1) M = M from
    funext fun U => by rw [hrep, hfix r t U]] at h
  rw [← hrep, ← h]

variable {F : S.Point → ℂ}

/-- The pullback of a factorization whose constants extend to fixed maps. -/
def pullbackObj (X : MixedFactorization S F)
    (hlift : ∀ w, ∃ f ∈ regularMaps S.ring X.carrier,
      (∀ (r : Root n ℓ') t, S.mapRep X.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w) :
    MixedFactorization S' fun z => F (φ.toFun z) where
  carrier := X.carrier
  rep := φ.pullRep X.rep
  rational := φ.isRationalRep_pullRep X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep h w := X.sign_rep _ w
  diff := φ.pull X.diff
  homogeneous := φ.isHomogeneous_pull X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := X.filtered
    refine ⟨N, Φ, h0, hN, hanti, fun k h w hw => hrep k _ w hw, hsign, fun T hT z k w hw => ?_⟩
    simp only [pull, Forms.reindex_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun A _ => ?_
    by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (hraise A (fun e => hT ?_) _ k w hw)
      rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).1, e, Finset.image_empty]
  total_total := EquivariantFactorization.total_total_of_const
    (φ.isRationalRep_pullRep X.rational) X.sign_sign
    (φ.isHomogeneous_pull X.homogeneous).regular (φ.isHomogeneous_pull X.homogeneous).parity
    fun v => by
      obtain ⟨f, hf, hfix, hv⟩ := hlift v
      have hM : Forms.single (∅ : Finset (Root n ℓ)) f ∈ S.cochains X.carrier :=
        single_mem_cochains _ hf
      have hMfix := φ.isRootFixed_single hfix
      have e : φ.pull (Forms.single ∅ f) = Forms.single ∅ fun _ => v := by
        rw [pull, Forms.reindex_single_empty]
        simp only [hv]
      rw [← e, φ.totalOp_pull X (φ.isRationalRep_pullRep X.rational) (fun _ _ _ => rfl) rfl hM
          hMfix,
        φ.totalOp_pull X (φ.isRationalRep_pullRep X.rational) (fun _ _ _ => rfl) rfl
          (X.total_mem_cochains hM) (φ.isRootFixed_total X hM hMfix)]
      refine (congrArg φ.pull (X.total_total _ hM)).trans ?_
      funext T z
      show φ.pull (S.potentialMul F (Forms.single ∅ f)) T z =
        F (φ.toFun z) • φ.pull (Forms.single ∅ f) T z
      rw [Forms.reindex_apply, Forms.reindex_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun A _ => smul_comm _ _ _

end CopyMap

end MatrixFactorization.BorelSpace
