/-
Operators supported near a plaquette.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Site
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Operators supported near a plaquette

The notion of support by commutation is that of acting only on the edges and spins at the
plaquette, and it is closed under products.

* `StringNet.SurfaceLattice.IsSupportedNear.mul`: products of operators supported near a
  plaquette are supported near it.
* `StringNet.SurfaceLattice.IsSupportedNear.mem_span_local`: on a finite lattice with finite
  spins such an operator is a combination of products of site operators that are the identity
  away from the plaquette.
* `StringNet.SurfaceLattice.IsSupportedNear.commute_of_disjoint`: operators supported near two
  plaquettes with no edge or vertex near both commute.
-/

noncomputable section

open scoped TensorProduct

namespace StringNet

section Generic

variable {k : Type*} [Field k] {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

variable [Finite ι] [∀ i, Module.Finite k (V i)]

/-- The operators made of an operator on each factor of a finite tensor product of
finite-dimensional spaces span all operators. -/
theorem span_range_piTensorProduct_map :
    Submodule.span k (Set.range (PiTensorProduct.map :
      (∀ i, Module.End k (V i)) → Module.End k (⨂[k] i, V i))) = ⊤ := by
  classical
  cases nonempty_fintype ι
  let b := fun i => Module.finBasis k (V i)
  let B := Basis.piTensorProduct b
  let u : ∀ (_ _ : ∀ i, Fin (Module.finrank k (V i))), Module.End k (⨂[k] i, V i) := fun p q =>
    PiTensorProduct.map fun i => ((b i).coord (q i)).smulRight (b i (p i))
  have hu : ∀ p q r, u p q (B r) = if r = q then B p else 0 := by
    intro p q r
    rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
    split_ifs with h
    · subst h
      rw [Basis.piTensorProduct_apply]
      congr
      funext i
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact (PiTensorProduct.tprod k).map_coord_zero i (by simp [Ne.symm hi])
  refine eq_top_iff.2 fun T _ => ?_
  have hT : T = ∑ p, ∑ q, B.repr (T (B q)) p • u p q := by
    refine B.ext fun r => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hu, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (B.sum_repr _).symm
  rw [hT]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)] in
/-- A finite tensor product of finite-dimensional spaces is finite-dimensional. -/
theorem finite_piTensorProduct (Z : ι → Type*) [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]
    [∀ i, Module.Finite k (Z i)] : Module.Finite k (⨂[k] i, Z i) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun i => Module.finBasis k (Z i))

/-- Tensor products of spanning families of operators span all operators. -/
theorem span_image2_map {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [Module.Finite k A] [Module.Finite k B] {s : Set (Module.End k A)}
    {t : Set (Module.End k B)} (hs : Submodule.span k s = ⊤) (ht : Submodule.span k t = ⊤) :
    Submodule.span k (Set.image2 (fun a b => TensorProduct.map a b) s t) = ⊤ := by
  refine eq_top_iff.2 fun T _ => ?_
  obtain ⟨z, rfl⟩ := (homTensorHomEquiv k A B A B).surjective T
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h := Submodule.apply_mem_map₂ (TensorProduct.mapBilinear (RingHom.id k) A B A B)
      (show a ∈ Submodule.span k s by simp [hs]) (show b ∈ Submodule.span k t by simp [ht])
    rw [Submodule.map₂_span_span] at h
    rw [homTensorHomEquiv_apply]
    exact h
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ (hx trivial) (hy trivial)

variable {X : Type*} [AddCommGroup X] [Module k X]
  (φ : (∀ i, Module.End k (V i)) →* Module.End k X) {T : Module.End k X}

omit [∀ i, Module.Finite k (V i)] in
/-- What commutes with the operators on single factors commutes with their products. -/
theorem commute_of_commute_single [DecidableEq ι] (f : ∀ i, Module.End k (V i))
    (h : ∀ i, f i ≠ 1 → ∀ a, Commute T (φ (Pi.mulSingle i a))) : Commute T (φ f) := by
  classical
  cases nonempty_fintype ι
  suffices H : ∀ s : Finset ι, Commute T (φ fun i => if i ∈ s then f i else 1) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [← Pi.one_def]
  | @insert a s ha ih =>
    have e : (fun i => if i ∈ insert a s then f i else 1) =
        Pi.mulSingle a (f a) * fun i => if i ∈ s then f i else 1 := by
      funext i
      rcases eq_or_ne i a with rfl | hi <;> simp [*]
    rw [e, map_mul]
    refine Commute.mul_right ?_ ih
    by_cases h1 : f a = 1
    · simp [h1]
    · exact h a h1 _

omit [Finite ι] in
/-- An operator that commutes with the operators on a factor lies in the span of the products
that are the identity on it. -/
theorem mem_span_of_commute [DecidableEq ι]
    (hadd : ∀ f i a b, φ (Function.update f i (a + b)) =
      φ (Function.update f i a) + φ (Function.update f i b))
    (hsmul : ∀ f i (c : k) a, φ (Function.update f i (c • a)) = c • φ (Function.update f i a))
    {Y : Set (Module.End k X)} (hY : ∀ y ∈ Y, ∀ f, Commute (φ f) y) (s : Finset ι)
    (hT : ∀ i ∈ s, ∀ a, Commute T (φ (Pi.mulSingle i a)))
    (h : T ∈ Submodule.span k {z | ∃ f, ∃ y ∈ Y, φ f * y = z}) :
    T ∈ Submodule.span k {z | ∃ f, (∀ i ∈ s, f i = 1) ∧ ∃ y ∈ Y, φ f * y = z} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert a s ha ih =>
    specialize ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    rcases isEmpty_or_nonempty (Fin (Module.finrank k (V a))) with h0 | ⟨⟨j₀⟩⟩
    · have hV : ∀ x : Module.End k (V a), x = 1 := fun x =>
        (Module.finBasis k (V a)).ext fun j => isEmptyElim j
      refine Submodule.span_mono ?_ ih
      rintro z ⟨f, hf, hy⟩
      refine ⟨f, fun i hi => ?_, hy⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hV _, hf i hi]
    let b := Module.finBasis k (V a)
    let l : Fin (Module.finrank k (V a)) → Module.End k (V a) := fun j =>
      (b.coord j₀).smulRight (b j)
    let r : Fin (Module.finrank k (V a)) → Module.End k (V a) := fun j =>
      (b.coord j).smulRight (b j₀)
    have sandwich : ∀ x : Module.End k (V a),
        ∑ j, l j * x * r j = b.repr (x (b j₀)) j₀ • (1 : Module.End k (V a)) := fun x => by
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smulRight_apply, map_smul,
        LinearMap.smul_apply, Module.End.one_apply, l, r, Module.Basis.coord_apply, smul_smul]
      conv_rhs => rw [← b.sum_repr y, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    have sum_update : ∀ (f : ∀ i, Module.End k (V i)) (J : Finset (Fin (Module.finrank k (V a))))
        (g : Fin (Module.finrank k (V a)) → Module.End k (V a)),
        φ (Function.update f a (∑ j ∈ J, g j)) = ∑ j ∈ J, φ (Function.update f a (g j)) := by
      intro f J g
      exact map_sum (AddMonoidHom.mk' (fun x => φ (Function.update f a x)) (hadd f a)) g J
    let Φ : Module.End k (Module.End k X) := ∑ j,
      LinearMap.mulLeftRight k (φ (Pi.mulSingle a (l j)), φ (Pi.mulSingle a (r j)))
    have hΦ : ∀ Z, Φ Z = ∑ j, φ (Pi.mulSingle a (l j)) * Z * φ (Pi.mulSingle a (r j)) :=
      fun Z => by simp [Φ]
    have fix_T : Φ T = T := by
      have hone : ∑ j, l j * r j = 1 := by
        have := sandwich 1
        simpa [b] using this
      rw [hΦ]
      have : ∀ j, φ (Pi.mulSingle a (l j)) * T * φ (Pi.mulSingle a (r j)) =
          T * φ (Function.update 1 a (l j * r j)) := fun j => by
        rw [← (hT a (Finset.mem_insert_self a s) (l j)).eq, mul_assoc, ← map_mul,
          ← Pi.mulSingle_mul]
        rfl
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, ← sum_update, hone,
        show Function.update (1 : ∀ i, Module.End k (V i)) a 1 = 1 from
          Function.update_eq_self a _, map_one, mul_one]
    rw [← fix_T]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
    · rintro z ⟨f, hf, y, hy, rfl⟩
      have : Φ (φ f * y) = b.repr (f a (b j₀)) j₀ • (φ (Function.update f a 1) * y) := by
        rw [hΦ, ← smul_mul_assoc, ← hsmul, ← sandwich, sum_update, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, mul_assoc, ← (hY y hy _).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
        congr 2
        funext i
        rcases eq_or_ne i a with rfl | hi <;> simp [*]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun i hi => ?_, y, hy, rfl⟩)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp
      · rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi)), hf i hi]
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

end Generic

namespace SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat

universe w v u v₂ u₂

attribute [local instance] Classical.propDecidable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} {L : SurfaceLattice V W E}
  {p q : L.Plaquette} {T T' : Module.End k (L.Space k C M)}

/-- The products of operators supported near a plaquette are supported near it. -/
theorem IsSupportedNear.mul (h : L.IsSupportedNear k C M p T)
    (h' : L.IsSupportedNear k C M p T') : L.IsSupportedNear k C M p (T * T') :=
  ⟨fun e a b A => (h.1 e a b A).mul_left (h'.1 e a b A),
    fun w a b A => (h.2.1 w a b A).mul_left (h'.2.1 w a b A),
    fun v a A => (h.2.2.1 v a A).mul_left (h'.2.2.1 v a A),
    fun w a A => (h.2.2.2 w a A).mul_left (h'.2.2.2 w a A)⟩

/-- A bulk edge near a plaquette has an end on it. -/
def EdgeNear (L : SurfaceLattice V W E) (p : L.Plaquette) (e : E) : Prop :=
  (∃ v i, L.leg v i = e ∧ L.OnPlaquette p v) ∨
    ∃ w, L.boundaryLeg w = e ∧ L.BoundaryOnPlaquette p w

/-- A boundary edge near a plaquette has an end on it. -/
def BoundaryEdgeNear (L : SurfaceLattice V W E) (p : L.Plaquette) (w : W) : Prop :=
  L.BoundaryOnPlaquette p w ∨ L.BoundaryOnPlaquette p (L.next w)

/-- The products of site operators that are the identity away from a plaquette. -/
def localMaps (L : SurfaceLattice V W E) (p : L.Plaquette) :
    Set (Module.End k (L.Space k C M)) :=
  {z | ∃ fE fW fV fB, (∀ e, ¬ L.EdgeNear p e → fE e = 1) ∧
    (∀ w, ¬ L.BoundaryEdgeNear p w → fW w = 1) ∧ (∀ v, ¬ L.OnPlaquette p v → fV v = 1) ∧
    (∀ w, ¬ L.BoundaryOnPlaquette p w → fB w = 1) ∧ L.siteMap k C M fE fW fV fB = z}

variable (k C M L) in
/-- The identity on every site is the identity. -/
theorem siteMap_one : L.siteMap k C M 1 1 1 1 = 1 := by
  simp only [siteMap, Pi.one_def, Module.End.one_eq_id, PiTensorProduct.map_id]
  exact (congrArg₂ TensorProduct.map TensorProduct.map_id TensorProduct.map_id).trans
    TensorProduct.map_id

variable (k C M L) in
/-- The operators on the bulk edges. -/
def edgeHom : (E → Module.End k (SimpleClass C → k)) →* Module.End k (L.Space k C M) where
  toFun f := L.siteMap k C M f 1 1 1
  map_one' := L.siteMap_one k C M
  map_mul' f g := by simp [siteMap_mul]

variable (k C M L) in
/-- The operators on the boundary edges. -/
def boundaryEdgeHom : (W → Module.End k (SimpleClass M → k)) →* Module.End k (L.Space k C M) where
  toFun f := L.siteMap k C M 1 f 1 1
  map_one' := L.siteMap_one k C M
  map_mul' f g := by simp [siteMap_mul]

variable (k C M L) in
/-- The operators on the bulk vertices. -/
def vertexHom : (∀ v, Module.End k (L.BulkSite k C v)) →* Module.End k (L.Space k C M) where
  toFun f := L.siteMap k C M 1 1 f 1
  map_one' := L.siteMap_one k C M
  map_mul' f g := by simp [siteMap_mul]

variable (k C M L) in
/-- The operators on the boundary vertices. -/
def boundaryVertexHom :
    (∀ w, Module.End k (L.BoundarySite k C M w)) →* Module.End k (L.Space k C M) where
  toFun f := L.siteMap k C M 1 1 1 f
  map_one' := L.siteMap_one k C M
  map_mul' f g := by simp [siteMap_mul]

variable [Finite V] [Finite W] [Finite E]

/-- An operator supported near a plaquette commutes with the products of site operators that are
the identity near it. -/
theorem IsSupportedNear.commute_siteMap_of_away (h : L.IsSupportedNear k C M p T)
    {fE : E → Module.End k (SimpleClass C → k)} {fW : W → Module.End k (SimpleClass M → k)}
    {fV : ∀ v, Module.End k (L.BulkSite k C v)}
    {fB : ∀ w, Module.End k (L.BoundarySite k C M w)}
    (hE : ∀ e, L.EdgeNear p e → fE e = 1) (hW : ∀ w, L.BoundaryEdgeNear p w → fW w = 1)
    (hV : ∀ v, L.OnPlaquette p v → fV v = 1)
    (hB : ∀ w, L.BoundaryOnPlaquette p w → fB w = 1) :
    Commute T (L.siteMap k C M fE fW fV fB) := by
  have e : L.siteMap k C M fE fW fV fB = L.edgeHom k C M fE * L.boundaryEdgeHom k C M fW *
      L.vertexHom k C M fV * L.boundaryVertexHom k C M fB := by
    simp [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, siteMap_mul]
  rw [e]
  refine Commute.mul_right (Commute.mul_right (Commute.mul_right ?_ ?_) ?_) ?_
  · refine commute_of_commute_single (L.edgeHom k C M) fE fun x hx a => h.1 x ?_ ?_ a
    · exact fun v i hvi hv => hx (hE x (.inl ⟨v, i, hvi, hv⟩))
    · exact fun w hwx hw => hx (hE x (.inr ⟨w, hwx, hw⟩))
  · refine commute_of_commute_single (L.boundaryEdgeHom k C M) fW fun x hx a => h.2.1 x ?_ ?_ a
    · exact fun hw => hx (hW x (.inl hw))
    · exact fun hw => hx (hW x (.inr hw))
  · exact commute_of_commute_single (L.vertexHom k C M) fV fun x hx a =>
      h.2.2.1 x (fun hv => hx (hV x hv)) a
  · exact commute_of_commute_single (L.boundaryVertexHom k C M) fB fun x hx a =>
      h.2.2.2 x (fun hw => hx (hB x hw)) a

variable [Finite (SimpleClass C)] [Finite (SimpleClass M)]
  [∀ v, Module.Finite k (L.BulkSite k C v)] [∀ w, Module.Finite k (L.BoundarySite k C M w)]

/-- The products of site operators span all operators. -/
theorem span_siteMap :
    Submodule.span k {z | ∃ fE fW fV fB, L.siteMap k C M fE fW fV fB = z} = ⊤ := by
  have := finite_piTensorProduct (k := k) (fun _ : E => SimpleClass C → k)
  have := finite_piTensorProduct (k := k) (fun _ : W => SimpleClass M → k)
  have := finite_piTensorProduct (k := k) (fun v => L.BulkSite k C v)
  have := finite_piTensorProduct (k := k) (fun w => L.BoundarySite k C M w)
  have h := span_image2_map
    (span_image2_map (span_range_piTensorProduct_map (k := k) (V := fun _ : E => SimpleClass C → k))
      (span_range_piTensorProduct_map (k := k) (V := fun _ : W => SimpleClass M → k)))
    (span_image2_map (span_range_piTensorProduct_map (k := k) (V := fun v => L.BulkSite k C v))
      (span_range_piTensorProduct_map (k := k) (V := fun w => L.BoundarySite k C M w)))
  refine eq_top_iff.2 (h.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨_, ⟨fE, rfl⟩, _, ⟨fW, rfl⟩, rfl⟩, _, ⟨_, ⟨fV, rfl⟩, _, ⟨fB, rfl⟩, rfl⟩, rfl⟩
  exact ⟨fE, fW, fV, fB, rfl⟩

/-- An operator supported near a plaquette acts on the edges and spins at it only. -/
theorem IsSupportedNear.mem_span_local (h : L.IsSupportedNear k C M p T) :
    T ∈ Submodule.span k (L.localMaps p) := by
  cases nonempty_fintype E
  cases nonempty_fintype W
  cases nonempty_fintype V
  have h₀ : T ∈ Submodule.span k {z | ∃ fE fW fV fB, L.siteMap k C M fE fW fV fB = z} := by
    simp [span_siteMap]
  have h₁ := mem_span_of_commute (L.edgeHom k C M)
    (Y := {z | ∃ fW fV fB, L.siteMap k C M 1 fW fV fB = z})
    (fun f e a b => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_add, TensorProduct.map_add_left]; rfl)
    (fun f e c a => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_smul, TensorProduct.map_smul_left]; rfl)
    (by
      rintro _ ⟨fW, fV, fB, rfl⟩ f
      exact commute_siteMap (fun _ => Commute.one_right _)
        (fun _ => Commute.one_left _) (fun _ => Commute.one_left _) fun _ => Commute.one_left _)
    (Finset.univ.filter fun e => ¬ L.EdgeNear p e)
    (fun e he a => h.1 e
      (fun v i hvi hv => (Finset.mem_filter.1 he).2 (.inl ⟨v, i, hvi, hv⟩))
      (fun w hwe hw => (Finset.mem_filter.1 he).2 (.inr ⟨w, hwe, hw⟩)) a)
    (Submodule.span_mono (by
      rintro _ ⟨fE, fW, fV, fB, rfl⟩
      exact ⟨fE, _, ⟨fW, fV, fB, rfl⟩, by simp [edgeHom, siteMap_mul]⟩) h₀)
  have h₂ := mem_span_of_commute (L.boundaryEdgeHom k C M)
    (Y := {z | ∃ fE fV fB, (∀ e, ¬ L.EdgeNear p e → fE e = 1) ∧
      L.siteMap k C M fE 1 fV fB = z})
    (fun f e a b => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_add, TensorProduct.map_add_left,
        TensorProduct.map_add_right]; rfl)
    (fun f e c a => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_smul,
        TensorProduct.map_smul_left, TensorProduct.map_smul_right]; rfl)
    (by
      rintro _ ⟨fE, fV, fB, -, rfl⟩ f
      exact commute_siteMap (fun _ => Commute.one_left _)
        (fun _ => Commute.one_right _) (fun _ => Commute.one_left _) fun _ => Commute.one_left _)
    (Finset.univ.filter fun w => ¬ L.BoundaryEdgeNear p w)
    (fun w hw a => h.2.1 w (fun h' => (Finset.mem_filter.1 hw).2 (.inl h'))
      (fun h' => (Finset.mem_filter.1 hw).2 (.inr h')) a)
    (Submodule.span_mono (by
      rintro _ ⟨fE, hE, _, ⟨fW, fV, fB, rfl⟩, rfl⟩
      exact ⟨fW, _, ⟨fE, fV, fB, fun e he => hE e (by simp [he]), rfl⟩,
        by simp [edgeHom, boundaryEdgeHom, siteMap_mul]⟩) h₁)
  have h₃ := mem_span_of_commute (L.vertexHom k C M)
    (Y := {z | ∃ fE fW fB, (∀ e, ¬ L.EdgeNear p e → fE e = 1) ∧
      (∀ w, ¬ L.BoundaryEdgeNear p w → fW w = 1) ∧ L.siteMap k C M fE fW 1 fB = z})
    (fun f e a b => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_add, TensorProduct.map_add_left,
        TensorProduct.map_add_right]; rfl)
    (fun f e c a => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_smul,
        TensorProduct.map_smul_left, TensorProduct.map_smul_right]; rfl)
    (by
      rintro _ ⟨fE, fW, fB, -, -, rfl⟩ f
      exact commute_siteMap (fun _ => Commute.one_left _)
        (fun _ => Commute.one_left _) (fun _ => Commute.one_right _) fun _ => Commute.one_left _)
    (Finset.univ.filter fun v => ¬ L.OnPlaquette p v)
    (fun v hv a => h.2.2.1 v (Finset.mem_filter.1 hv).2 a)
    (Submodule.span_mono (by
      rintro _ ⟨fW, hW, _, ⟨fE, fV, fB, hE, rfl⟩, rfl⟩
      exact ⟨fV, _, ⟨fE, fW, fB, hE, fun w hw => hW w (by simp [hw]), rfl⟩,
        by simp [boundaryEdgeHom, vertexHom, siteMap_mul]⟩) h₂)
  have h₄ := mem_span_of_commute (L.boundaryVertexHom k C M)
    (Y := {z | ∃ fE fW fV, (∀ e, ¬ L.EdgeNear p e → fE e = 1) ∧
      (∀ w, ¬ L.BoundaryEdgeNear p w → fW w = 1) ∧ (∀ v, ¬ L.OnPlaquette p v → fV v = 1) ∧
      L.siteMap k C M fE fW fV 1 = z})
    (fun f e a b => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_add,
        TensorProduct.map_add_right]; rfl)
    (fun f e c a => by
      dsimp only [edgeHom, boundaryEdgeHom, vertexHom, boundaryVertexHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
      simp [siteMap, PiTensorProduct.map_update_smul,
        TensorProduct.map_smul_right]; rfl)
    (by
      rintro _ ⟨fE, fW, fV, -, -, -, rfl⟩ f
      exact commute_siteMap (fun _ => Commute.one_left _)
        (fun _ => Commute.one_left _) (fun _ => Commute.one_left _) fun _ => Commute.one_right _)
    (Finset.univ.filter fun w => ¬ L.BoundaryOnPlaquette p w)
    (fun w hw a => h.2.2.2 w (Finset.mem_filter.1 hw).2 a)
    (Submodule.span_mono (by
      rintro _ ⟨fV, hV, _, ⟨fE, fW, fB, hE, hW, rfl⟩, rfl⟩
      exact ⟨fB, _, ⟨fE, fW, fV, hE, hW, fun v hv => hV v (by simp [hv]), rfl⟩,
        by simp [vertexHom, boundaryVertexHom, siteMap_mul]⟩) h₃)
  refine Submodule.span_mono ?_ h₄
  rintro _ ⟨fB, hB, _, ⟨fE, fW, fV, hE, hW, hV, rfl⟩, rfl⟩
  exact ⟨fE, fW, fV, fB, hE, hW, hV, fun w hw => hB w (by simp [hw]),
    by simp [boundaryVertexHom, siteMap_mul]⟩

/-- Operators supported near two plaquettes with no edge or vertex near both commute. -/
theorem IsSupportedNear.commute_of_disjoint (h : L.IsSupportedNear k C M p T)
    (h' : L.IsSupportedNear k C M q T') (hE : ∀ e, L.EdgeNear p e → ¬ L.EdgeNear q e)
    (hW : ∀ w, L.BoundaryEdgeNear p w → ¬ L.BoundaryEdgeNear q w)
    (hV : ∀ v, L.OnPlaquette p v → ¬ L.OnPlaquette q v)
    (hB : ∀ w, L.BoundaryOnPlaquette p w → ¬ L.BoundaryOnPlaquette q w) : Commute T T' := by
  refine Submodule.span_induction (p := fun X _ => Commute X T') ?_ (Commute.zero_left _)
    (fun _ _ _ _ => Commute.add_left) (fun c _ _ hx => hx.smul_left c) h.mem_span_local
  rintro _ ⟨fE, fW, fV, fB, he, hw, hv, hb, rfl⟩
  exact (h'.commute_siteMap_of_away (fun e he' => he e fun hp => hE e hp he')
    (fun w hw' => hw w fun hp => hW w hp hw') (fun v hv' => hv v fun hp => hV v hp hv')
    (fun w hw' => hb w fun hp => hB w hp hw')).symm

section Finite

variable [IsLocallyFinite k C] [IsLocallyFinite k M]

omit [Finite V] [Finite W] [Finite E] [Finite (SimpleClass M)]
  [∀ v, Module.Finite k (L.BulkSite k C v)] [∀ w, Module.Finite k (L.BoundarySite k C M w)] in
/-- The spins of a bulk vertex are finite-dimensional. -/
theorem finite_bulkSite (v : V) : Module.Finite k (L.BulkSite k C v) := by
  cases nonempty_fintype (SimpleClass C)
  have : ∀ t : Fin 3 → SimpleClass C,
      Module.Finite k (bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out) := fun t => by
    cases L.split v <;> exact IsLocallyFinite.finite_hom _ _
  exact Module.Finite.pi

omit [Finite V] [Finite W] [Finite E] [IsLocallyFinite k C] [Linear k C]
  [∀ v, Module.Finite k (L.BulkSite k C v)] [∀ w, Module.Finite k (L.BoundarySite k C M w)] in
/-- The spins of a boundary vertex are finite-dimensional. -/
theorem finite_boundarySite (w : W) : Module.Finite k (L.BoundarySite k C M w) := by
  cases nonempty_fintype (SimpleClass C)
  cases nonempty_fintype (SimpleClass M)
  have : ∀ t : SimpleClass C × SimpleClass M × SimpleClass M,
      Module.Finite k (boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out) :=
          fun t => by
    cases L.boundarySplit w <;> exact IsLocallyFinite.finite_hom _ _
  exact Module.Finite.pi

end Finite

end SurfaceLattice

end StringNet

end
