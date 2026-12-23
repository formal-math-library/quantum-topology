/-
Quasi-isomorphisms of p-DG bimodules and tensor products.
-/
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedAdjoint
import Canon.Published5.PDGTensor

/-!
# Tensor products and quasi-isomorphisms of bimodules

For a p-DG bimodule `X` over `A` and `B` and a p-complex `T` the graded linear maps `X → T` form a
p-DG module over `B` (`Published5.PDG.homMod`), and morphisms from `P` to it are the maps
`X ⊗_B P → T` of p-complexes.  A quasi-isomorphism of bimodules therefore stays one after tensoring
with a module `P` that is left orthogonal to the quasi-isomorphisms
(`Published5.PDG.isQuasiIso_tensorHom`).
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

universe u

/-- The homotopy sum of `h`, summed from the other end. -/
theorem sum_homotopy_apply {k M N : Type*} [CommRing k] [AddCommGroup M] [_root_.Module k M]
    [AddCommGroup N] [_root_.Module k N] (p : ℕ) (dM : M →ₗ[k] M) (dN : N →ₗ[k] N) (h : M →ₗ[k] N)
    (m : M) : (∑ i ∈ Finset.range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i))) m =
      ∑ i ∈ Finset.range p, (dN ^ i) (h ((dM ^ (p - 1 - i)) m)) := by
  rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
  rfl

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {R S : Alg k p δ} (V : Mod R) (W : Mod S)

/-- The linear maps of degree `n` between two graded modules. -/
def homDegree (n : ℤ) : Submodule k (V.carrier →ₗ[k] W.carrier) where
  carrier := {f | ∀ i, ∀ v ∈ V.grading i, f v ∈ W.grading (i + n)}
  add_mem' hf hg i v hv := add_mem (hf i v hv) (hg i v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf i v hv := Submodule.smul_mem _ c (hf i v hv)

/-- Maps of different degrees are independent. -/
theorem iSupIndep_homDegree : iSupIndep (homDegree V W) := by
  refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun f hf hf' => ?_
  refine Soergel.Internal.ext_of_isInternal _ V.isInternal fun i v hv => ?_
  have hW := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 W.isInternal
  refine Submodule.disjoint_def.1 (iSupIndep_def.1 hW.1 (i + n)) _ (hf i v hv) ?_
  have h : (⨆ (m) (_ : m ≠ n), homDegree V W m) ≤
      (⨆ (j) (_ : j ≠ i + n), W.grading j).comap (LinearMap.applyₗ v) :=
    iSup₂_le fun m hm g hg => le_iSup₂_of_le (f := fun j (_ : j ≠ i + n) => W.grading j) (i + m)
      (fun h => hm (add_left_cancel h)) le_rfl (hg i v hv)
  exact h hf'

/-- The sums of maps of all degrees. -/
def homSum : Submodule k (V.carrier →ₗ[k] W.carrier) :=
  ⨆ n, homDegree V W n

/-- A map of one degree is such a sum. -/
theorem homDegree_le (n : ℤ) : homDegree V W n ≤ homSum V W :=
  le_iSup (homDegree V W) n

/-- They are the direct sum of the maps of the single degrees. -/
theorem isInternal_homSum :
    DirectSum.IsInternal fun n => (homDegree V W n).comap (homSum V W).subtype := by
  have hmap (n : ℤ) : ((homDegree V W n).comap (homSum V W).subtype).map (homSum V W).subtype =
      homDegree V W n := by
    rw [Submodule.map_comap_subtype, inf_eq_right]
    exact homDegree_le V W n
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun f hf hf' => Subtype.ext ?_)
    (eq_top_iff.2 fun f _ => ?_)
  · refine Submodule.disjoint_def.1 (iSupIndep_def.1 (iSupIndep_homDegree V W) n) _ hf ?_
    have h := Submodule.mem_map_of_mem (f := (homSum V W).subtype) hf'
    simp only [Submodule.map_iSup, hmap] at h
    exact h
  · have h : f.1 ∈ (⨆ n, (homDegree V W n).comap (homSum V W).subtype).map
        (homSum V W).subtype := by
      simp only [Submodule.map_iSup, hmap]
      exact f.2
    obtain ⟨g, hg, hgf⟩ := h
    exact Subtype.ext hgf ▸ hg

/-- The differential `f ↦ ∂ f - f ∂`. -/
def homD : Module.End k (V.carrier →ₗ[k] W.carrier) :=
  LinearMap.llcomp k V.carrier W.carrier W.carrier W.d - LinearMap.lcomp k W.carrier V.d

/-- The differential of a map. -/
theorem homD_apply (f : V.carrier →ₗ[k] W.carrier) (v : V.carrier) :
    homD V W f v = W.d (f v) - f (V.d v) :=
  rfl

/-- The differential raises degrees by `δ`. -/
theorem homD_mem {n : ℤ} {f : V.carrier →ₗ[k] W.carrier} (hf : f ∈ homDegree V W n) :
    homD V W f ∈ homDegree V W (n + δ) := fun i v hv => by
  refine sub_mem ?_ ?_
  · rw [← add_assoc]
    exact W.map_mem _ _ (hf i v hv)
  · rw [add_comm n, ← add_assoc]
    exact hf _ _ (V.map_mem i v hv)

/-- The differential preserves the sums of maps of all degrees. -/
theorem homD_mem_homSum {f : V.carrier →ₗ[k] W.carrier} (hf : f ∈ homSum V W) :
    homD V W f ∈ homSum V W := by
  have h : homSum V W ≤ (homSum V W).comap (homD V W) :=
    iSup_le fun n f hf => homDegree_le V W (n + δ) (homD_mem V W hf)
  exact h hf

/-- In characteristic `p` the differential is `p`-nilpotent. -/
theorem homD_pow [hp : Fact p.Prime] [CharP k p] : homD V W ^ p = 0 := by
  let L : Module.End k (V.carrier →ₗ[k] W.carrier) :=
    LinearMap.llcomp k V.carrier W.carrier W.carrier W.d
  let M : Module.End k (V.carrier →ₗ[k] W.carrier) := LinearMap.lcomp k W.carrier V.d
  have hL (i : ℕ) (f : V.carrier →ₗ[k] W.carrier) : (L ^ i) f = (W.d ^ i).comp f := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  have hM (i : ℕ) (f : V.carrier →ₗ[k] W.carrier) : (M ^ i) f = f.comp (V.d ^ i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ, Module.End.mul_apply, ih]; rfl
  cases subsingleton_or_nontrivial (Module.End k (V.carrier →ₗ[k] W.carrier)) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP (Module.End k (V.carrier →ₗ[k] W.carrier)) p :=
      (CharP.charP_iff_prime_eq_zero hp.out).2 (by
        rw [← map_natCast (algebraMap k _), CharP.cast_eq_zero, map_zero])
    refine (sub_pow_char_of_commute p (x := L) (y := M) (LinearMap.ext fun f => rfl)).trans
      (LinearMap.ext fun f => ?_)
    rw [LinearMap.sub_apply, hL, hM, V.pow_eq_zero, W.pow_eq_zero]
    simp

variable [Fact p.Prime] [CharP k p] {A B : Alg k p δ} (X : Bimodule A B) (T : Mod S)

/-- Right multiplication by `b` on a bimodule. -/
def mulRight : B.carrierᵐᵒᵖ →ₐ[k] Module.End k X.carrier :=
  (actions X).rsmul

/-- Right multiplication by `b` preserves the sums of maps of all degrees. -/
theorem comp_mulRight_mem (b : B.carrier) {f : X.carrier →ₗ[k] T.carrier} (hf : f ∈ homSum X T) :
    f ∘ₗ mulRight X (op b) ∈ homSum X T := by
  induction b using Soergel.Internal.induction_of_isInternal _ B.isPDGAlgebra.isInternal with
  | zero => rw [op_zero, map_zero, LinearMap.comp_zero]; exact zero_mem _
  | add a b ha hb => rw [op_add, map_add, LinearMap.comp_add]; exact add_mem ha hb
  | mem j b hb =>
    have h : homSum X T ≤ (homSum X T).comap (LinearMap.lcomp k T.carrier (mulRight X (op b))) :=
      iSup_le fun n f hf => homDegree_le X T (j + n) fun i x hx => by
        rw [← add_assoc, add_comm i]
        exact hf _ _
          (X.smul_mem (inr_mem (show op b ∈ (opposite B).grading j from ⟨b, hb, rfl⟩)) hx)
    exact h hf

/-- The graded linear maps from a bimodule `X` over `A` and `B` to a p-complex `T`, as a p-DG module
over `B` with the action `(b • f) x = f (x · b)`. -/
def homMod : Mod B :=
  letI : _root_.Module B.carrier (homSum X T) :=
    { smul := fun b f => ⟨f.1 ∘ₗ mulRight X (op b), comp_mulRight_mem X T b f.2⟩
      one_smul := fun f => Subtype.ext (congrArg (f.1 ∘ₗ ·) (map_one (mulRight X)))
      mul_smul := fun a b f =>
        Subtype.ext (congrArg (f.1 ∘ₗ ·) (map_mul (mulRight X) (op b) (op a)))
      smul_zero := fun _ => Subtype.ext (LinearMap.zero_comp _)
      smul_add := fun _ _ _ => Subtype.ext (LinearMap.add_comp _ _ _)
      add_smul := fun a b f => Subtype.ext ((congrArg (f.1 ∘ₗ ·)
        (map_add (mulRight X) (op a) (op b))).trans (LinearMap.comp_add _ _ _))
      zero_smul := fun f => Subtype.ext ((congrArg (f.1 ∘ₗ ·) (map_zero (mulRight X))).trans
        (LinearMap.comp_zero _)) }
  haveI : IsScalarTower k B.carrier (homSum X T) :=
    ⟨fun r b f => Subtype.ext ((congrArg (f.1 ∘ₗ ·) (map_smul (mulRight X) r (op b))).trans
      (LinearMap.comp_smul _ _ _))⟩
  { carrier := homSum X T
    grading := fun n => (homDegree X T n).comap (homSum X T).subtype
    d := (homD X T).restrict fun f hf => homD_mem_homSum X T hf
    isInternal := isInternal_homSum X T
    smul_mem := fun i j b f hb hf n x hx => by
      rw [← add_assoc, add_comm n]
      exact hf _ _ (X.smul_mem (inr_mem (show op b ∈ (opposite B).grading i from ⟨b, hb, rfl⟩)) hx)
    map_mem := fun n f hf => homD_mem X T hf
    leibniz := fun b f => Subtype.ext (LinearMap.ext fun x => by
      have h : X.d (mulRight X (op b) x) =
          mulRight X (op (B.d b)) x + mulRight X (op b) (X.d x) :=
        (X.leibniz _ x).trans (congrArg (· • x + _) (d_inr (B := opposite B) (op b)))
      change T.d (f.1 (mulRight X (op b) x)) - f.1 (mulRight X (op b) (X.d x)) =
        f.1 (mulRight X (op (B.d b)) x) +
          (T.d (f.1 (mulRight X (op b) x)) - f.1 (X.d (mulRight X (op b) x)))
      rw [h, map_add]
      abel)
    pow_eq_zero := LinearMap.ext fun f => Subtype.ext (by
      rw [Module.End.pow_restrict p]
      exact LinearMap.congr_fun (homD_pow X T) f.1) }

/-- The elements of `homMod X T` as linear maps. -/
def homCoe : (homMod X T).carrier →ₗ[k] X.carrier →ₗ[k] T.carrier :=
  (homSum X T).subtype

/-- The elements of `homMod X T` are determined by their values. -/
theorem homCoe_injective : Function.Injective (homCoe X T) :=
  Subtype.val_injective

/-- The iterated differential of an element. -/
theorem homCoe_d_pow (i : ℕ) (f : (homMod X T).carrier) :
    homCoe X T (((homMod X T).d ^ i) f) = (homD X T ^ i) (homCoe X T f) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl

omit [Fact p.Prime] [CharP k p] in
/-- Composition with a map of one degree preserves the sums of maps of all degrees. -/
theorem comp_mem_homSum {V V' : Mod R} {c : ℤ} {g : V.carrier →ₗ[k] V'.carrier}
    (hg : ∀ i, ∀ v ∈ V.grading i, g v ∈ V'.grading (i + c)) {f : V'.carrier →ₗ[k] W.carrier}
    (hf : f ∈ homSum V' W) : f ∘ₗ g ∈ homSum V W := by
  have h : homSum V' W ≤ (homSum V W).comap (LinearMap.lcomp k W.carrier g) :=
    iSup_le fun n f hf => homDegree_le V W (c + n) fun i v hv => by
      rw [← add_assoc]
      exact hf _ _ (hg i v hv)
  exact h hf

variable {X T}

/-- Composition with a null-homotopic map is null-homotopic. -/
theorem isNullHomotopic_homMod {e : X.carrier → X.carrier}
    (he : IsNullHomotopic k (M := X) (N := X) e) {E : (homMod X T).carrier → (homMod X T).carrier}
    (hE : ∀ f x, homCoe X T (E f) x = homCoe X T f (e x)) :
    IsNullHomotopic k (M := homMod X T) (N := homMod X T) E := by
  obtain ⟨h, hdeg, hh⟩ := he
  let H : (homMod X T).carrier →ₗ[k] (homMod X T).carrier :=
    (LinearMap.lcomp k T.carrier h).restrict fun f hf => comp_mem_homSum T
      (c := -(((p : ℤ) - 1) * δ)) hdeg hf
  refine ⟨H, fun n f hf i x hx => ?_, fun f => homCoe_injective X T (LinearMap.ext fun x => ?_)⟩
  · have h₁ := hf _ _ (hdeg i x hx)
    rwa [show i - ((p : ℤ) - 1) * δ + n = i + (n - ((p : ℤ) - 1) * δ) by ring] at h₁
  · let Φ : (X.carrier →ₗ[k] X.carrier) →ₗ[k]
        (homMod X T).carrier →ₗ[k] X.carrier →ₗ[k] T.carrier :=
      (LinearMap.llcomp k X.carrier X.carrier T.carrier ∘ₗ homCoe X T).flip
    have hΦ (g : X.carrier →ₗ[k] X.carrier) : Φ (X.d.comp g - g.comp X.d) =
        (homD X T).comp (Φ g) - (Φ g).comp (homMod X T).d := by
      refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
      change homCoe X T f (X.d (g x) - g (X.d x)) =
        (T.d (homCoe X T f (g x)) - homCoe X T f (g (X.d x))) -
          (T.d (homCoe X T f (g x)) - homCoe X T f (X.d (g x)))
      rw [map_sub]
      abel
    have key := congrArg (fun F => F f) (PComplex.map_sum_homotopy X.d X.d Fact.out
      (CharP.cast_eq_zero k p) (homMod X T).d (homD X T) Φ hΦ h)
    rw [sum_homotopy_apply] at key
    refine (hE f x).trans ((congrArg (homCoe X T f) ((hh x).trans
      (sum_homotopy_apply p X.d X.d h x).symm)).trans ((LinearMap.congr_fun key x).trans ?_))
    rw [map_sum]
    simp only [homCoe_d_pow]
    rfl

variable {X' : Bimodule A B} {T' : Mod S}

/-- Composition with a map of bimodules. -/
def homPre (μ : X ⟶ X') (T : Mod S) : homMod X' T ⟶ homMod X T where
  toLinearMap :=
    { toFun := fun f => ⟨homCoe X' T f ∘ₗ Mod.Hom.base μ, comp_mem_homSum T (c := 0)
        (fun i x hx => (add_zero i).symm ▸ μ.map_mem i x hx) f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun b f => homCoe_injective X T (LinearMap.ext fun x =>
        congrArg (homCoe X' T f) (μ.toLinearMap.map_smul (inr A (opposite B) (op b)) x).symm) }
  map_mem _ _ hf i x hx := hf i _ (μ.map_mem i x hx)
  map_d f := homCoe_injective X T (LinearMap.ext fun x =>
    congrArg (fun y => T.d (homCoe X' T f (μ.toLinearMap x)) - homCoe X' T f y) (μ.map_d x).symm)

/-- Composition with a morphism of p-complexes. -/
def homPost (X : Bimodule A B) (t : T ⟶ T') : homMod X T ⟶ homMod X T' where
  toLinearMap :=
    { toFun := fun f => ⟨Mod.Hom.base t ∘ₗ homCoe X T f, by
        have h : homSum X T ≤ (homSum X T').comap
            (LinearMap.llcomp k X.carrier T.carrier T'.carrier (Mod.Hom.base t)) :=
          iSup_le fun n f hf => homDegree_le X T' n fun i x hx => t.map_mem _ _ (hf i x hx)
        exact h f.2⟩
      map_add' := fun _ _ => homCoe_injective X T' (LinearMap.comp_add _ _ _)
      map_smul' := fun _ _ => rfl }
  map_mem _ _ hf i x hx := t.map_mem _ _ (hf i x hx)
  map_d f := homCoe_injective X T' (LinearMap.ext fun x =>
    (map_sub t.toLinearMap (T.d (homCoe X T f x)) (homCoe X T f (X.d x))).trans
      (congrArg (· - t.toLinearMap (homCoe X T f (X.d x))) (t.map_d (homCoe X T f x))))

/-- Composition with a quasi-isomorphism of bimodules is a quasi-isomorphism. -/
theorem isQuasiIso_homPre {μ : X ⟶ X'} (hμ : IsQuasiIso μ) (T : Mod S) :
    IsQuasiIso (homPre μ T) := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ := hμ
  let G : (homMod X T).carrier →ₗ[k] (homMod X' T).carrier :=
    (LinearMap.lcomp k T.carrier g).restrict fun f hf => comp_mem_homSum T (c := 0)
      (fun i x hx => (add_zero i).symm ▸ hg i x hx) hf
  refine ⟨G, fun n f hf i x hx => hf i _ (hg i x hx), fun f => homCoe_injective X' T
    (LinearMap.ext fun x => congrArg (fun y => T.d (homCoe X T f (g x)) - homCoe X T f y)
      (hgd x).symm), isNullHomotopic_homMod h₂ fun f x => ?_,
    isNullHomotopic_homMod h₁ fun f x => ?_⟩
  · exact (map_sub (homCoe X' T f) _ _).symm
  · exact (map_sub (homCoe X T f) _ _).symm

variable {P : Mod B} {U U' : Mod A}

/-- The map out of `X ⊗_B P` that corresponds to a map from `P` to the maps out of `X`. -/
def homUncurry (G : P.carrier →ₗ[B.carrier] (homMod X U).carrier) :
    (tensor X P).carrier →ₗ[k] U.carrier :=
  tensorLift (homCoe X U ∘ₗ G.restrictScalars k).flip fun b x q =>
    congrArg (fun f => homCoe X U f x) (G.map_smul b q).symm

/-- A null-homotopic map corresponds to a null-homotopic one. -/
theorem isNullHomotopic_homUncurry {G : P.carrier →ₗ[B.carrier] (homMod X U).carrier}
    (hG : IsNullHomotopic B.carrier (M := P) (N := homMod X U) G) :
    IsNullHomotopic k (M := tensor X P) (N := U) (homUncurry G) := by
  obtain ⟨h, hdeg, hh⟩ := hG
  refine ⟨homUncurry h, fun i z hz =>
    tensor_map_mem (homUncurry h) (fun a b hab x hx q hq => ?_) hz, fun z => ?_⟩
  · have h₁ := hdeg b q hq a x hx
    rwa [← add_sub_assoc, hab] at h₁
  · obtain ⟨z, rfl⟩ := proj_surjective X P z
    let Φ : (P.carrier →ₗ[k] (homMod X U).carrier) →ₗ[k] X.carrier ⊗[k] P.carrier →ₗ[k] U.carrier :=
      TensorProduct.uncurry (RingHom.id k) X.carrier P.carrier U.carrier ∘ₗ
        LinearMap.lflip.toLinearMap ∘ₗ
          LinearMap.llcomp k P.carrier (homMod X U).carrier (X.carrier →ₗ[k] U.carrier)
            (homCoe X U)
    have hΦ (g : P.carrier →ₗ[k] (homMod X U).carrier) :
        Φ ((homMod X U).d.comp g - g.comp P.d) = U.d.comp (Φ g) - (Φ g).comp (totalD X P) := by
      refine TensorProduct.ext' fun x q => ?_
      change (U.d (homCoe X U (g q) x) - homCoe X U (g q) (X.d x)) - homCoe X U (g (P.d q)) x =
        U.d (homCoe X U (g q) x) - Φ g (X.d x ⊗ₜ[k] q + x ⊗ₜ[k] P.d q)
      rw [map_add, sub_sub]
      rfl
    have hproj (g : P.carrier →ₗ[B.carrier] (homMod X U).carrier) (z : X.carrier ⊗[k] P.carrier) :
        homUncurry g (proj X P z) = Φ (g.restrictScalars k) z :=
      LinearMap.congr_fun (TensorProduct.ext' (g := homUncurry g ∘ₗ proj X P)
        (h := Φ (g.restrictScalars k)) fun _ _ => rfl) z
    have hS : G.restrictScalars k = ∑ i ∈ Finset.range p,
        ((homMod X U).d ^ (p - 1 - i)).comp ((h.restrictScalars k).comp (P.d ^ i)) :=
      LinearMap.ext fun q => (hh q).trans (sum_homotopy_apply p _ _ (h.restrictScalars k) q).symm
    have key := LinearMap.congr_fun (PComplex.map_sum_homotopy P.d (homMod X U).d Fact.out
      (CharP.cast_eq_zero k p) (totalD X P) U.d Φ hΦ (h.restrictScalars k)) z
    rw [sum_homotopy_apply] at key
    refine (hproj G z).trans ((congrArg (fun g => Φ g z) hS).trans (key.trans ?_))
    refine Finset.sum_congr rfl fun i _ => congrArg (U.d ^ i) ?_
    exact (hproj h _).symm.trans (congrArg (homUncurry h) (tensorD_pow_proj X P _ z).symm)

/-- The morphism that takes `q` to `x ↦ x ⊗ q`. -/
def homUnit (X : Bimodule A B) (P : Mod B) : P ⟶ homMod X (tensor X P) where
  toLinearMap :=
    { toFun := fun q => ⟨(tmul X P).flip q, by
        induction q using Soergel.Internal.induction_of_isInternal _ P.isInternal with
        | zero => rw [map_zero]; exact zero_mem _
        | add q r hq hr => rw [map_add]; exact add_mem hq hr
        | mem j q hq => exact homDegree_le _ _ j fun i x hx => tmul_mem hx hq⟩
      map_add' := fun q r => homCoe_injective X _ (map_add (tmul X P).flip q r)
      map_smul' := fun b q => homCoe_injective X _ (LinearMap.ext fun x => tmul_smul b x q) }
  map_mem _ _ hq _ _ hx := tmul_mem hx hq
  map_d q := homCoe_injective X _ (LinearMap.ext fun x =>
    ((congrArg (· - tmul X P (X.d x) q) (d_tmul x q)).trans (add_sub_cancel_left _ _)).symm)

omit [Fact p.Prime] [CharP k p] in
/-- Morphisms out of a left orthogonal module lift along quasi-isomorphisms, up to homotopy. -/
theorem exists_lift_of_leftOrthogonal (hP : (quasiIso B).LeftOrthogonal ((toHomotopy B).obj P))
    {M N : Mod B} {f : M ⟶ N} (hf : IsQuasiIso f) (g : P ⟶ N) :
    ∃ h : P ⟶ M, (toHomotopy B).map (h ≫ f) = (toHomotopy B).map g := by
  obtain ⟨h, hh⟩ := (hP ((toHomotopy B).map f) ⟨f, hf, rfl⟩).2 ((toHomotopy B).map g)
  obtain ⟨h, rfl⟩ := (toHomotopy B).map_surjective h
  exact ⟨h, ((toHomotopy B).map_comp h f).trans hh⟩

omit [Fact p.Prime] [CharP k p] in
/-- The lift is unique up to homotopy. -/
theorem map_eq_of_leftOrthogonal (hP : (quasiIso B).LeftOrthogonal ((toHomotopy B).obj P))
    {M N : Mod B} {f : M ⟶ N} (hf : IsQuasiIso f) {g h : P ⟶ M}
    (e : (toHomotopy B).map (g ≫ f) = (toHomotopy B).map (h ≫ f)) :
    (toHomotopy B).map g = (toHomotopy B).map h :=
  (hP ((toHomotopy B).map f) ⟨f, hf, rfl⟩).1
    (((toHomotopy B).map_comp g f).symm.trans (e.trans ((toHomotopy B).map_comp h f)))

/-- **A quasi-isomorphism of bimodules stays one after tensoring with a module that is left
orthogonal to the quasi-isomorphisms.** -/
theorem isQuasiIso_tensorHom {μ : X ⟶ X'} (hμ : IsQuasiIso μ)
    (hP : (quasiIso B).LeftOrthogonal ((toHomotopy B).obj P)) :
    IsQuasiIso (tensorHom μ (𝟙 P)) := by
  let m := tensorHom μ (𝟙 P)
  obtain ⟨G, hG⟩ := exists_lift_of_leftOrthogonal hP (isQuasiIso_homPre hμ (tensor X P))
    (homUnit X P)
  have hG' : (toHomotopy B).map (G ≫ homPost X' m) = (toHomotopy B).map (homUnit X' P) := by
    refine map_eq_of_leftOrthogonal hP (isQuasiIso_homPre hμ (tensor X' P)) ?_
    have h₁ : (G ≫ homPost X' m) ≫ homPre μ _ = (G ≫ homPre μ _) ≫ homPost X m := rfl
    have h₂ : homUnit X P ≫ homPost X m = homUnit X' P ≫ homPre μ _ := rfl
    rw [h₁, ← h₂]
    exact ((toHomotopy B).map_comp _ _).trans
      ((congrArg (· ≫ (toHomotopy B).map (homPost X m)) hG).trans
        ((toHomotopy B).map_comp _ _).symm)
  let g := homUncurry G.toLinearMap
  refine ⟨g, fun i z hz => tensor_map_mem g
    (fun a b hab x hx q hq => hab ▸ G.map_mem b q hq a x hx) hz, ?_, ?_, ?_⟩
  · refine LinearMap.congr_fun (tensor_ext (f := g ∘ₗ (tensor X' P).d)
      (g := (tensor X P).d ∘ₗ g) fun x q => ?_)
    have h := congrArg (fun f => homCoe X' (tensor X P) f x) (G.map_d q)
    refine (map_add g (tmul X' P (X'.d x) q) (tmul X' P x (P.d q))).trans ?_
    exact (congrArg (g (tmul X' P (X'.d x) q) + ·) h).trans (add_sub_cancel _ _)
  · exact (isNullHomotopic_homUncurry
      (G := (G ≫ homPre μ (tensor X P)).toLinearMap - (homUnit X P).toLinearMap)
      ((functor_map_eq_iff _ _).1 hG)).congr (LinearMap.congr_fun (tensor_ext
        (f := homUncurry ((G ≫ homPre μ (tensor X P)).toLinearMap - (homUnit X P).toLinearMap))
        (g := g ∘ₗ Mod.Hom.base m - LinearMap.id) fun _ _ => rfl))
  · exact (isNullHomotopic_homUncurry
      (G := (G ≫ homPost X' m).toLinearMap - (homUnit X' P).toLinearMap)
      ((functor_map_eq_iff _ _).1 hG')).congr (LinearMap.congr_fun (tensor_ext
        (f := homUncurry ((G ≫ homPost X' m).toLinearMap - (homUnit X' P).toLinearMap))
        (g := Mod.Hom.base m ∘ₗ g - LinearMap.id) fun _ _ => rfl))

end Published5.PDG
