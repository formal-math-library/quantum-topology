import Canon.Lemmas.StableMappingClass.RationalLoop.BarResolution
import Canon.Lemmas.StableMappingClass.RationalLoop.RankTheorem

/-!
# The linear part on the quotient of an acyclic simplicial vector space

For `0 → W → P → V → 0` with `P` acyclic the linear part of the identity of `V` in degree `j + 1`
has at most the rank of the linear part of the identity of `W` in degree `j`: in the resolution
of `ℚ[V]` only the term with one factor `W` carries a linear part.

## Main results

* `StableMappingClass.RationalLoop.rankLE_linearPart_quo`: the bound.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

/-- Combinations of intertwined maps are intertwined. -/
theorem seqCoeff_intertwine {M M' N N' : SMod} (D r : ℕ) {u : ℕ → (M ⟶ M')} {v : ℕ → (N ⟶ N')}
    {φ : M ⟶ N} {ψ : M' ⟶ N'} (h : ∀ k, u k ≫ ψ = φ ≫ v k) :
    seqCoeff D r u ≫ ψ = φ ≫ seqCoeff D r v := by
  simp only [seqCoeff, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, h]

/-- The map of kernels of a commutative square. -/
def kerMap {M N M' N' : SMod} {f : M ⟶ N} {f' : M' ⟶ N'} (a : M ⟶ M') (b : N ⟶ N')
    (h : a ≫ f' = f ≫ b) : kerObj f ⟶ kerObj f' :=
  kerLift f' (kerIncl f ≫ a)
    (by rw [Category.assoc, h, ← Category.assoc, kerIncl_comp, zero_comp])

/-- The map of kernels after the inclusion. -/
theorem kerMap_incl {M N M' N' : SMod} {f : M ⟶ N} {f' : M' ⟶ N'} (a : M ⟶ M') (b : N ⟶ N')
    (h : a ≫ f' = f ≫ b) : kerMap a b h ≫ kerIncl f' = kerIncl f ≫ a :=
  kerLift_incl _ _ _

/-- An exact pair of maps gives a short exact sequence of their kernels. -/
def imageSES {A B C : SMod} (f : A ⟶ B) (g : B ⟶ C) (h : f ≫ g = 0)
    (hex : ∀ (m : ℕ) (u : B.obj (op ⦋m⦌)), (g.app _).hom u = 0 → ∃ y, (f.app _).hom y = u) :
    SES where
  sub := kerObj f
  mid := A
  quo := kerObj g
  incl := kerIncl f
  proj := kerLift g f h
  incl_injective _ := Subtype.val_injective
  proj_surjective m := fun u => (hex m u.1 u.2).imp fun _ hy => Subtype.ext hy
  comp_eq_zero := by
    refine ker_hom_ext _ ?_
    rw [Category.assoc, kerLift_incl, kerIncl_comp, zero_comp]
  exists_of_proj_eq_zero _ x hx := ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩

/-- Endomorphisms commuting with an exact pair act on its short exact sequence. -/
def imageSESHom {A B C : SMod} {f : A ⟶ B} {g : B ⟶ C} {h : f ≫ g = 0}
    {hex : ∀ (m : ℕ) (u : B.obj (op ⦋m⦌)), (g.app _).hom u = 0 → ∃ y, (f.app _).hom y = u}
    (a : A ⟶ A) (b : B ⟶ B) (c : C ⟶ C) (hf : a ≫ f = f ≫ b) (hg : b ≫ g = g ≫ c) :
    SES.Hom (imageSES f g h hex) (imageSES f g h hex) where
  sub := kerMap a b hf
  mid := a
  quo := kerMap b c hg
  comm_incl := kerMap_incl a b hf
  comm_proj := by
    refine ker_hom_ext _ ?_
    show (a ≫ kerLift g f h) ≫ kerIncl g = (kerLift g f h ≫ kerMap b c hg) ≫ kerIncl g
    rw [Category.assoc, kerLift_incl, Category.assoc, kerMap_incl, ← Category.assoc,
      kerLift_incl, hf]

/-- A map with a retraction is injective on homology. -/
theorem homolMap_injective_of_retract {M N : SMod} {f : M ⟶ N} (g : N ⟶ M) (h : f ≫ g = 𝟙 M)
    (n : ℕ) : Function.Injective (homolMap f n) :=
  Function.LeftInverse.injective (g := homolMap g n) fun x => by
    rw [← LinearMap.comp_apply, ← homolMap_comp, h, homolMap_id, LinearMap.id_apply]

/-- In degree zero the rank on the quotient is at most that in the middle. -/
theorem RankLE.quo_zero {S : SES} (φ : SES.Hom S S) {r : ℕ}
    (h : RankLE (homolMap φ.mid 0) r) : RankLE (homolMap φ.quo 0) r := by
  refine (h.comp_left (homolMap S.proj 0)).of_range_le ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := S.proj_zero_surjective x
  exact ⟨y, (LinearMap.congr_fun (SES.proj_comm φ 0) y).symm⟩

/-- If a map of a sequence is nilpotent on the sub-object one degree down, a power of it on the
quotient has at most the rank it has in the middle. -/
theorem RankLE.quo_succ {S : SES} (φ : SES.Hom S S) {i r N : ℕ}
    (hm : RankLE (homolMap φ.mid (i + 1)) r) (hs : homolMap φ.sub i ^ N = 0) :
    RankLE (homolMap φ.quo (i + 1) ^ (2 * (N + 1))) r := by
  have ha := comp_pow_of_comm (SES.proj_comm φ (i + 1)).symm (N + 1)
  have hq := comp_pow_of_comm (SES.δ_comm φ i) (N + 1)
  have h0 : homolMap φ.sub i ^ (N + 1) = 0 := by rw [pow_succ, hs, zero_mul]
  have h := RankLE.middle (N := 1) (r := r) (s := 0) (S.exists_proj_eq (n := i)) ha.symm hq.symm
    (by
      rw [pow_one]
      exact RankLE.pow_mono (N := 1) (by rwa [pow_one]) (Nat.le_add_left 1 N))
    (h0 ▸ rankLE_zero)
  rwa [← pow_mul, add_zero, Nat.mul_comm] at h

/-- The linear part of the identity of a connected homotopy monoid is idempotent. -/
theorem HMonoid.linearPart_id_idem {X : SSet.{0}} (A : HMonoid X) (hA : A.IsConnected) {d : ℕ}
    (hd : 1 ≤ d) : IsIdempotentElem (A.linearPart (𝟙 X) d) := by
  let e := A.linearPart (𝟙 X) d
  have hk : ∀ k, e ∘ₗ mapH (A.power k) d = (k : ℚ) ^ 1 • e := fun k => by
    rw [← A.linearPart_comp, Category.comp_id]
    have h := (A.isPolySeq_multiple hA d (𝟙 X)).seqCoeff_mul k 1
    rw [if_pos hd] at h
    refine Eq.trans (congrArg (seqCoeff d 1) (funext fun n => ?_)) h
    exact ((A.multiple_mul (𝟙 X) k n).mapH_eq d).symm
  have he : (LinearMap.compRight ℚ e) e = e := by
    calc (LinearMap.compRight ℚ e) e
        = seqCoeff d 1 fun k => e ∘ₗ mapH (A.power k) d := map_seqCoeff _ d 1 _
      _ = e := by
          simp only [hk]
          rw [seqCoeff_pow hd, if_pos rfl]
  exact he

namespace HMonoid

variable {X : SSet.{0}} (A : HMonoid X)

/-- The multiples of the identity on a tensor power of the reduced part. -/
def tensorPowerOp (k : ℕ) : ∀ m, tensorPower X m ⟶ tensorPower X m
  | 0 => 𝟙 _
  | m + 1 => tensorPowerOp k m ⊗ₘ reducedMap (A.power k)

/-- A tensor power with a positive exponent is a direct summand of the reduced part of a connected
homotopy monoid, compatibly with the multiples of the identity. -/
theorem exists_retract_tensorPower (hA : A.IsConnected) : ∀ m, ∃ (Y : SSet.{0}) (B : HMonoid Y),
    B.IsConnected ∧ ∃ (τ : tensorPower X (m + 1) ⟶ reduced Y)
      (ρ : reduced Y ⟶ tensorPower X (m + 1)), τ ≫ ρ = 𝟙 _ ∧
        ∀ k, A.tensorPowerOp k (m + 1) ≫ τ = τ ≫ reducedMap (B.power k)
  | 0 => ⟨X, A, hA, (λ_ _).hom, (λ_ _).inv, Iso.hom_inv_id _, fun k => by
      show (𝟙 (𝟙_ SMod) ⊗ₘ reducedMap (A.power k)) ≫ _ = _
      rw [id_tensorHom, leftUnitor_naturality]
      rfl⟩
  | m + 1 => by
    obtain ⟨Y, B, hB, τ, ρ, hτ, hcomm⟩ := exists_retract_tensorPower hA m
    have h₁ : (τ ▷ reduced X ≫ pairIncl Y X) ≫ pairRetract B.one A.one ≫ ρ ▷ reduced X =
        𝟙 (tensorPower X (m + 1) ⊗ reduced X) := by
      rw [Category.assoc, reassoc_of% (pairIncl_retract B.one A.one),
        ← MonoidalCategory.comp_whiskerRight, hτ, MonoidalCategory.id_whiskerRight]
    have h₂ : ∀ k, (A.tensorPowerOp k (m + 1) ⊗ₘ reducedMap (A.power k)) ≫
        τ ▷ reduced X ≫ pairIncl Y X =
          (τ ▷ reduced X ≫ pairIncl Y X) ≫ reducedMap ((B.pair A).power k) := fun k => by
      rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, hcomm, Category.comp_id,
        ← Category.id_comp (reducedMap (A.power k)), ← tensorHom_comp_tensorHom, Category.assoc,
        pairIncl_natural, B.pair_power, Category.assoc]
    exact ⟨Y ⊗ X, B.pair A, B.pair_isConnected A hB hA, _, _, h₁, h₂⟩

/-- The linear part vanishes on tensor powers with at least two factors. -/
theorem homolMap_tensorPowerOp_eq_zero (hA : A.IsConnected) (m : ℕ) {D d : ℕ} (hd : d ≤ D) :
    homolMap (seqCoeff D 1 fun k => A.tensorPowerOp k (m + 2)) d = 0 := by
  obtain ⟨Y, B, hB, τ, ρ, hτ, hcomm⟩ := A.exists_retract_tensorPower hA m
  have key : homolMap (seqCoeff D 1
      fun k => A.tensorPowerOp k (m + 1) ⊗ₘ reducedMap (A.power k)) d = 0 := by
    have hinj : Function.Injective (homolMap (τ ▷ reduced X) d) :=
      homolMap_injective_of_retract (ρ ▷ reduced X)
        (by rw [← MonoidalCategory.comp_whiskerRight, hτ, MonoidalCategory.id_whiskerRight]) d
    have hc : seqCoeff D 1 (fun k => A.tensorPowerOp k (m + 1) ⊗ₘ reducedMap (A.power k)) ≫
        τ ▷ reduced X =
          τ ▷ reduced X ≫ seqCoeff D 1 fun k => reducedMap (B.power k) ⊗ₘ reducedMap (A.power k) :=
      seqCoeff_intertwine D 1 fun k => by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, hcomm, Category.comp_id,
          tensorHom_comp_tensorHom, Category.id_comp]
    refine LinearMap.ext fun x => hinj ?_
    rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply, ← homolMap_comp, hc, homolMap_comp,
      B.homolMap_seqCoeff_tensor_eq_zero A hB hA hd, LinearMap.zero_comp, LinearMap.zero_apply]
  exact key

end HMonoid

variable (S : SES)

/-- The combination of the multiples of the identity which gives the linear part. -/
def barLinear (D p : ℕ) : barObj S p ⟶ barObj S p :=
  seqCoeff D 1 fun k => barOp S k p

/-- It commutes with the differentials. -/
theorem barLinear_diff (D p : ℕ) :
    barLinear S D (p + 1) ≫ barDiff S p = barDiff S p ≫ barLinear S D p :=
  seqCoeff_intertwine D 1 fun k => barOp_diff S k p

/-- It commutes with the augmentation. -/
theorem barLinear_end (D : ℕ) : barLinear S D 0 ≫ barEnd S =
    barEnd S ≫ seqCoeff D 1 fun k => freeS.map ((linearMonoid S.quo).power k) :=
  seqCoeff_intertwine D 1 fun k => barOp_end S k

/-- Forgetting the factor in the middle space. -/
def barCollapse : ∀ p, barObj S p ⟶ HMonoid.tensorPower (underlying S.sub) p
  | 0 => augment _
  | p + 1 => barCollapse p ▷ reduced (underlying S.sub)

/-- Forgetting commutes with the multiples of the identity. -/
theorem barCollapse_op (k : ℕ) : ∀ p, barOp S k p ≫ barCollapse S p =
    barCollapse S p ≫ (linearMonoid S.sub).tensorPowerOp k p
  | 0 => NatTrans.ext (funext fun n => map_coeffSum (((linearMonoid S.mid).power k).app n))
  | p + 1 => by
    let A := linearMonoid S.sub
    have h : (barOp S k p ⊗ₘ reducedMap (A.power k)) ≫
        barCollapse S p ▷ reduced (underlying S.sub) =
          barCollapse S p ▷ reduced (underlying S.sub) ≫
            (A.tensorPowerOp k p ⊗ₘ reducedMap (A.power k)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, barCollapse_op k p, Category.comp_id,
        tensorHom_comp_tensorHom, Category.id_comp]
    exact h

variable {S}

/-- The reduced part of a connected acyclic space has no homology. -/
theorem homol_reduced_eq_zero {X : SSet.{0}} (A : HMonoid X) (hA : A.IsConnected)
    (hX : ∀ (i : ℕ) (x : homol (freeS.obj X) (i + 1)), x = 0) :
    ∀ (i : ℕ) (x : homol (reduced X) i), x = 0
  | 0, x => A.homol_reduced_zero hA x
  | i + 1, _ => homolMap_kerIncl_injective A.one (i + 1) ((hX i _).trans (map_zero _).symm)

/-- The short exact sequence at a term of the resolution. -/
abbrev barSES (S : SES) (p : ℕ) : SES :=
  imageSES (barDiff S (p + 1)) (barDiff S p) (barDiff_comp S p) (exists_barDiff_succ_eq S p)

/-- The linear part on a short exact sequence of the resolution. -/
abbrev barSESHom (S : SES) (D p : ℕ) : SES.Hom (barSES S p) (barSES S p) :=
  imageSESHom (barLinear S D (p + 2)) (barLinear S D (p + 1)) (barLinear S D p)
    (barLinear_diff S D (p + 1)) (barLinear_diff S D p)

/-- The short exact sequence at the start of the resolution. -/
abbrev barSESZero (S : SES) : SES :=
  imageSES (barDiff S 0) (barEnd S) (barDiff_end S) (exists_barDiff_zero_eq S)

/-- The linear part at the start of the resolution. -/
abbrev barSESHomZero (S : SES) (D : ℕ) : SES.Hom (barSESZero S) (barSESZero S) :=
  imageSESHom (barLinear S D 1) (barLinear S D 0)
    (seqCoeff D 1 fun k => freeS.map ((linearMonoid S.quo).power k))
    (barLinear_diff S D 0) (barLinear_end S D)

section Acyclic

variable (hP : (linearMonoid S.mid).IsConnected)
  (hPa : ∀ (i : ℕ) (x : homol (freeS.obj (underlying S.mid)) (i + 1)), x = 0)

include hP hPa in
/-- Forgetting the factor in the middle space is injective on homology, after tensoring. -/
theorem homolMap_barCollapse_injective : ∀ (p : ℕ) (T : SMod) (i : ℕ),
    Function.Injective (homolMap (barCollapse S p ▷ T) i)
  | 0, T, i => by
    have hsur : ∀ n, Function.Surjective ((augment (underlying S.mid)).app (op ⦋n⦌)).hom :=
      fun n q => by
        let r : ℚ := q
        refine ⟨r • pointElt (0 : S.mid.obj (op ⦋n⦌)), ?_⟩
        exact (map_smul _ _ _).trans
          ((congrArg (fun t : ℚ => r • t) (augment_simplexElt _ _)).trans (mul_one r))
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := ((kerSES (augment (underlying S.mid)) hsur).tensor T).exists_incl_eq x hx
    exact (congrArg _ (homol_tensor_left_eq_zero i
      (fun j _ => homol_reduced_eq_zero (linearMonoid S.mid) hP hPa j) a)).trans (map_zero _)
  | p + 1, T, i => by
    let R := reduced (underlying S.sub)
    have h : Function.Injective (homolMap ((barCollapse S p ▷ R) ▷ T) i) := by
      rw [show (barCollapse S p ▷ R) ▷ T = (α_ _ _ _).hom ≫
        barCollapse S p ▷ (R ⊗ T) ≫ (α_ _ _ _).inv by simp, homolMap_comp, homolMap_comp]
      rw [LinearMap.coe_comp, LinearMap.coe_comp]
      refine ((homolMap_injective_of_retract
        (f := (α_ (HMonoid.tensorPower (underlying S.sub) p) R T).inv)
        (α_ (HMonoid.tensorPower (underlying S.sub) p) R T).hom (Iso.inv_hom_id _) i).comp
          (homolMap_barCollapse_injective p (R ⊗ T) i)).comp ?_
      exact homolMap_injective_of_retract (f := (α_ (barObj S p) R T).hom)
        (α_ (barObj S p) R T).inv (Iso.hom_inv_id _) i
    exact h

include hP hPa in
/-- The linear part of the terms with two or more factors vanishes. -/
theorem homolMap_barLinear_eq_zero (hW : (linearMonoid S.sub).IsConnected) (p : ℕ) {D i : ℕ}
    (hi : i ≤ D) : homolMap (barLinear S D (p + 2)) i = 0 := by
  refine LinearMap.ext fun x =>
    homolMap_barCollapse_injective hP hPa (p + 1) (reduced (underlying S.sub)) i ?_
  show homolMap (barCollapse S (p + 2)) i _ = homolMap (barCollapse S (p + 2)) i 0
  rw [← LinearMap.comp_apply, ← homolMap_comp, barLinear,
    seqCoeff_intertwine D 1 (fun k => barCollapse_op S k (p + 2)), homolMap_comp,
    (linearMonoid S.sub).homolMap_tensorPowerOp_eq_zero hW p hi, LinearMap.zero_comp,
    LinearMap.zero_apply, map_zero]

include hP hPa in
/-- The linear part of the term with one factor. -/
theorem rankLE_barLinear_one (hW : (linearMonoid S.sub).IsConnected) {D i r : ℕ} (hi : i ≤ D)
    (hr : RankLE ((linearMonoid S.sub).linearPart (𝟙 _) i) r) :
    RankLE (homolMap (barLinear S D 1) i) r := by
  let A := linearMonoid S.sub
  let c : barObj S 1 ⟶ 𝟙_ SMod ⊗ reduced (underlying S.sub) := barCollapse S 1
  have hop : ∀ k, barOp S k 1 ≫ c = c ≫ (𝟙 (𝟙_ SMod) ⊗ₘ reducedMap (A.power k)) :=
    fun k => barCollapse_op S k 1
  let τ : barObj S 1 ⟶ freeS.obj (underlying S.sub) :=
    c ≫ (λ_ _).hom ≫ kerIncl (augment _)
  have hinj : Function.Injective (homolMap τ i) := by
    rw [homolMap_comp, homolMap_comp, LinearMap.coe_comp, LinearMap.coe_comp]
    refine Function.Injective.comp (Function.Injective.comp
      (homolMap_kerIncl_injective A.one i) ?_) (homolMap_barCollapse_injective hP hPa 0 _ i)
    exact homolMap_injective_of_retract _ (Iso.hom_inv_id _) i
  have hc : barLinear S D 1 ≫ τ = τ ≫ seqCoeff D 1 fun k => freeS.map (A.power k) :=
    seqCoeff_intertwine D 1 fun k => by
      rw [reassoc_of% (hop k), id_tensorHom, leftUnitor_naturality_assoc, reducedMap,
        kerLift_incl, Category.assoc, Category.assoc]
  refine RankLE.of_injective hr (homolMap τ i) (homolMap τ i) hinj ?_
  rw [← homolMap_comp, hc, homolMap_comp, homolMap_seqCoeff]
  exact congrArg (· ∘ₗ _) (A.seqCoeff_power_eq hW hi)

include hP hPa in
/-- The linear part is nilpotent on the homology of the later kernels. -/
theorem exists_pow_barKer_eq_zero (hW : (linearMonoid S.sub).IsConnected) {D : ℕ} : ∀ i, i ≤ D →
    ∀ p, ∃ N, homolMap (barSESHom S D p).quo i ^ N = 0
  | 0, hi, p => ⟨1, (pow_one _).trans
      (RankLE.quo_zero (barSESHom S D p) (r := 0)
        ((homolMap_barLinear_eq_zero hP hPa hW p hi) ▸ rankLE_zero)).eq_zero⟩
  | i + 1, hi, p => by
    obtain ⟨N, hN⟩ := exists_pow_barKer_eq_zero hW i (Nat.le_of_succ_le hi) (p + 1)
    exact ⟨_, (RankLE.quo_succ (barSESHom S D p) (r := 0)
      ((homolMap_barLinear_eq_zero hP hPa hW p hi) ▸ rankLE_zero) hN).eq_zero⟩

include hP hPa in
/-- A power of the linear part on the first kernel has at most the rank of the linear part of the
sub-object. -/
theorem exists_rankLE_barKer (hW : (linearMonoid S.sub).IsConnected) {D : ℕ} :
    ∀ {i r : ℕ}, i ≤ D → RankLE ((linearMonoid S.sub).linearPart (𝟙 _) i) r →
      ∃ N, 0 < N ∧ RankLE (homolMap (barSESHomZero S D).quo i ^ N) r
  | 0, r, hi, hr => ⟨1, Nat.one_pos, by
      rw [pow_one]
      exact RankLE.quo_zero (barSESHomZero S D) (rankLE_barLinear_one hP hPa hW hi hr)⟩
  | i + 1, r, hi, hr => by
    obtain ⟨N, hN⟩ := exists_pow_barKer_eq_zero hP hPa hW i (D := D) (Nat.le_of_succ_le hi) 0
    exact ⟨2 * (N + 1), by omega,
      RankLE.quo_succ (barSESHomZero S D) (rankLE_barLinear_one hP hPa hW hi hr) hN⟩

include hP hPa in
/-- The linear part of the quotient in a degree has at most the rank of the linear part of the
sub-object in the degree below. -/
theorem rankLE_linearPart_quo (hW : (linearMonoid S.sub).IsConnected)
    (hV : (linearMonoid S.quo).IsConnected) {j r : ℕ}
    (hr : RankLE ((linearMonoid S.sub).linearPart (𝟙 _) j) r) :
    RankLE ((linearMonoid S.quo).linearPart (𝟙 _) (j + 1)) r := by
  let D := j + 1
  let A := linearMonoid S.quo
  have hsur : ∀ n, Function.Surjective ((barEnd S).app (op ⦋n⦌)).hom := by
    intro n u
    choose s hs using S.proj_surjective n
    let sec : (freeS.obj (underlying S.quo)).obj (op ⦋n⦌) ⟶ (barObj S 0).obj (op ⦋n⦌) :=
      ModuleCat.freeDesc (↾fun v : S.quo.obj (op ⦋n⦌) => barPoint (s v))
    have e : sec ≫ (barEnd S).app (op ⦋n⦌) = 𝟙 _ := freeS_ext fun v => by
      show ((barEnd S).app (op ⦋n⦌)).hom (sec.hom (simplexElt v)) = simplexElt v
      rw [show sec.hom (simplexElt v) = barPoint (s v) from ModuleCat.freeDesc_apply _ _]
      exact (barEnd_point _).trans (congrArg simplexElt (hs v))
    exact ⟨sec.hom u, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) u⟩
  let φ : SES.Hom (kerSES (barEnd S) hsur) (kerSES (barEnd S) hsur) :=
    { sub := (barSESHomZero S D).quo
      mid := barLinear S D 0
      quo := seqCoeff D 1 fun k => freeS.map (A.power k)
      comm_incl := kerMap_incl (barLinear S D 0) _ (barLinear_end S D)
      comm_proj := barLinear_end S D }
  have hq : homolMap φ.quo (j + 1) = A.linearPart (𝟙 _) (j + 1) := by
    exact (homolMap_seqCoeff D 1 (fun k => freeS.map (A.power k)) (j + 1)).trans
      (A.seqCoeff_power_eq hV le_rfl)
  have hinj : Function.Injective ((kerSES (barEnd S) hsur).δ j) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (kerSES (barEnd S) hsur).exists_proj_eq x hx
    rw [show y = 0 from hPa j y, map_zero]
  obtain ⟨N, hN0, hN⟩ := exists_rankLE_barKer hP hPa hW (D := D) (Nat.le_succ j) hr
  have he := A.linearPart_id_idem hV (Nat.le_add_left 1 j)
  have h0 : (kerSES (barEnd S) hsur).δ j ∘ₗ A.linearPart (𝟙 _) (j + 1) =
      homolMap φ.sub j ∘ₗ (kerSES (barEnd S) hsur).δ j :=
    (congrArg ((kerSES (barEnd S) hsur).δ j ∘ₗ ·) hq.symm).trans (SES.δ_comm φ j)
  have h : RankLE (A.linearPart (𝟙 _) (j + 1) ^ (N - 1 + 1)) r := by
    rw [Nat.sub_add_cancel hN0]
    exact RankLE.of_injective hN _ ((kerSES (barEnd S) hsur).δ j) hinj (comp_pow_of_comm h0 N)
  rwa [he.pow_succ_eq] at h

end Acyclic

end StableMappingClass.RationalLoop
