import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.Push

/-!
# The product with the Borel subgroup

Let the Borel subgroup `B` act on a space `S`.  On the product `B × S` one copy of `B` acts by left
translation of the first factor, and a second one by `c (b, z) = (b c⁻¹, c z)`.  The product maps to
`S` in two ways: by forgetting `b`, and by the action `(b, z) ↦ b z`, a projection that forgets the
second copy.

## Main definitions

* `FurtherTheory.translations`: the Borel subgroup with its two translations.
* `FurtherTheory.borelProduct`: the product.
* `FurtherTheory.forgetBorel`, `FurtherTheory.actionProjection`: the two maps.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The regular functions on the Borel subgroup: the polynomials in the entries and the inverses of
the diagonal entries. -/
def borelRing (n : ℕ) : Subalgebra ℂ (borelSubgroup n → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun (p : Fin n × Fin n) b => (b : GL (Fin n) ℂ).val p.1 p.2) ∪
    Set.range fun (i : Fin n) b => ((b : GL (Fin n) ℂ).val i i)⁻¹)

theorem entry_mem_borelRing (i j : Fin n) :
    (fun b : borelSubgroup n => (b : GL (Fin n) ℂ).val i j) ∈ borelRing n :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

theorem inv_entry_mem_borelRing (i : Fin n) :
    (fun b : borelSubgroup n => ((b : GL (Fin n) ℂ).val i i)⁻¹) ∈ borelRing n :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- An element of the Borel subgroup in `G × B × T_sc`. -/
def borelIncl (G : Type) [Group G] (n : ℕ) : borelSubgroup n →* EquivGroup G n 1 where
  toFun b := (1, fun _ => b, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (mul_one _).symm (Prod.ext rfl (mul_one _).symm)

theorem comp_borelIncl_mem {f : EquivGroup G n 1 → ℂ} (hf : f ∈ equivGroupRing R₀ n 1) :
    (fun b => f (borelIncl G n b)) ∈ borelRing n := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Subalgebra.algebraMap_mem _ (a 1)
    · exact entry_mem_borelRing p.2.1 p.2.2
    · exact inv_entry_mem_borelRing p.2
    · rcases hx with rfl | rfl | rfl | rfl <;> simp [borelIncl, ← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

omit [Group G] in
/-- A regular function of one element of the Borel subgroup is regular on the whole group. -/
theorem comp_copy_mem {ℓ : ℕ} (k : Fin ℓ) {a : borelSubgroup n → ℂ} (ha : a ∈ borelRing n) :
    (fun h : EquivGroup G n ℓ => a (h.2.1 k)) ∈ equivGroupRing R₀ n ℓ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, p), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A regular function on a product is regular along a map with regular components. -/
theorem comp_prodRing_mem {X Y Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {R' : Subalgebra ℂ (Y → ℂ)}
    {R'' : Subalgebra ℂ (X → ℂ)} {f : Z × Y → ℂ} (hf : f ∈ prodRing R R') {φ : X → Z × Y}
    (h₁ : ∀ a ∈ R, (fun x => a (φ x).1) ∈ R'') (h₂ : ∀ a ∈ R', (fun x => a (φ x).2) ∈ R'') :
    (fun x => f (φ x)) ∈ R'' := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    exacts [h₁ c hc, h₂ c hc]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

section Regular

variable {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {f g : Z → borelSubgroup n}

/-- Products of regular maps to the Borel subgroup are regular. -/
theorem comp_mul_mem (hf : ∀ a ∈ borelRing n, (fun z => a (f z)) ∈ R)
    (hg : ∀ a ∈ borelRing n, (fun z => a (g z)) ∈ R) {a : borelSubgroup n → ℂ}
    (ha : a ∈ borelRing n) : (fun z => a (f z * g z)) ∈ R := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · convert Subalgebra.sum_mem R fun k (_ : k ∈ Finset.univ) =>
        mul_mem (hf _ (entry_mem_borelRing p.1 k)) (hg _ (entry_mem_borelRing k p.2)) using 1
      funext z
      simp [Matrix.mul_apply]
    · convert mul_mem (hf _ (inv_entry_mem_borelRing i)) (hg _ (inv_entry_mem_borelRing i)) using 1
      funext z
      exact (congrArg _ (borel_diag_mul (f z) (g z) i)).trans (mul_inv _ _)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The inverse of a regular map to the Borel subgroup is regular. -/
theorem comp_inv_mem (hf : ∀ a ∈ borelRing n, (fun z => a (f z)) ∈ R) {a : borelSubgroup n → ℂ}
    (ha : a ∈ borelRing n) : (fun z => a (f z)⁻¹) ∈ R :=
  hf _ (comp_borelIncl_mem (inv_mem_equivGroupRing (R₀ := (⊤ : Subalgebra ℂ (Unit → ℂ)))
    (fun _ _ => Algebra.mem_top) (comp_copy_mem 0 ha)))

end Regular

/-! ### The product -/

/-- An element of the first copy of the Borel subgroup translates from the left, one of the second
from the right. -/
def translate (h : EquivGroup G n 2) (b : borelSubgroup n) : borelSubgroup n :=
  h.2.1 0 * b * (h.2.1 1)⁻¹

theorem translate_one (b : borelSubgroup n) : translate (1 : EquivGroup G n 2) b = b := by
  show (1 : borelSubgroup n) * b * 1⁻¹ = b
  simp

theorem translate_mul (g h : EquivGroup G n 2) (b : borelSubgroup n) :
    translate (g * h) b = translate g (translate h b) := by
  show g.2.1 0 * h.2.1 0 * b * (g.2.1 1 * h.2.1 1)⁻¹ =
    g.2.1 0 * (h.2.1 0 * b * (h.2.1 1)⁻¹) * (g.2.1 1)⁻¹
  simp [mul_assoc]

omit [Group G] in
theorem translate_mem {a : borelSubgroup n → ℂ} (ha : a ∈ borelRing n) :
    (fun q : EquivGroup G n 2 × borelSubgroup n => a (translate q.1 q.2)) ∈
      prodRing (equivGroupRing R₀ n 2) (borelRing n) :=
  comp_mul_mem (f := fun q : EquivGroup G n 2 × borelSubgroup n => q.1.2.1 0 * q.2)
    (g := fun q => (q.1.2.1 1)⁻¹)
    (fun _ hb => comp_mul_mem (f := fun q : EquivGroup G n 2 × borelSubgroup n => q.1.2.1 0)
      (fun _ hc => fst_mem_prodRing (comp_copy_mem 0 hc)) (fun _ hc => snd_mem_prodRing hc) hb)
    (fun _ hb => comp_inv_mem (f := fun q : EquivGroup G n 2 × borelSubgroup n => q.1.2.1 1)
      (fun _ hc => fst_mem_prodRing (comp_copy_mem 1 hc)) hb) ha

variable (S : BorelSpace G R₀ n 1)

/-- The Borel subgroup with its left and its right translations. -/
def translations : BorelSpace G R₀ n 2 where
  Point := borelSubgroup n
  action := { smul := translate, one_smul := translate_one, mul_smul := translate_mul }
  ring := borelRing n
  variety := isCoordinateRing_borel
  regular_inv := S.regular_inv
  regular_smul _ := translate_mem

variable {S} in
theorem translate_smul_mem {a : borelSubgroup n × S.Point → ℂ}
    (ha : a ∈ prodRing (borelRing n) S.ring) :
    (fun q : EquivGroup G n 2 × (borelSubgroup n × S.Point) =>
      a (translate q.1 q.2.1, restrictHom G n (innerCopy 1) q.1 • q.2.2)) ∈
      prodRing (equivGroupRing R₀ n 2) (prodRing (borelRing n) S.ring) := by
  refine comp_prodRing_mem ha (φ := fun q : EquivGroup G n 2 × (borelSubgroup n × S.Point) =>
    (translate q.1 q.2.1, restrictHom G n (innerCopy 1) q.1 • q.2.2)) (fun b hb => ?_)
    fun b hb => ?_
  · exact comp_prodRing_mem (translate_mem hb)
      (φ := fun q : EquivGroup G n 2 × (borelSubgroup n × S.Point) => (q.1, q.2.1))
      (fun c hc => fst_mem_prodRing hc) fun c hc => snd_mem_prodRing (fst_mem_prodRing hc)
  · exact comp_prodRing_mem (S.regular_smul b hb)
      (φ := fun q : EquivGroup G n 2 × (borelSubgroup n × S.Point) =>
        (restrictHom G n (innerCopy 1) q.1, q.2.2))
      (fun c hc => fst_mem_prodRing (mem_equivGroupRing_comp_restrictHom (innerCopy 1) hc))
      fun c hc => snd_mem_prodRing (snd_mem_prodRing hc)

/-- The product with the Borel subgroup: one copy acts by left translation of the first factor, the
second one by `c (b, z) = (b c⁻¹, c z)`, and `G × T_sc` acts on the second factor. -/
def borelProduct : BorelSpace G R₀ n 2 where
  Point := borelSubgroup n × S.Point
  action :=
    { smul := fun h p => (translate h p.1, restrictHom G n (innerCopy 1) h • p.2)
      one_smul := fun p => Prod.ext (translate_one p.1) (one_smul (EquivGroup G n 1) p.2)
      mul_smul := fun g h p => Prod.ext (translate_mul g h p.1)
        ((congrArg (· • p.2) (map_mul _ g h)).trans (mul_smul _ _ p.2)) }
  ring := prodRing (borelRing n) S.ring
  variety := isCoordinateRing_borel.prod S.variety
  regular_inv := S.regular_inv
  regular_smul _ := translate_smul_mem

/-- The map that forgets the element of the Borel subgroup. -/
def forgetBorel : Morphism (borelProduct S) S where
  toFun := Prod.snd
  copies := innerCopy 1
  regular _ := snd_mem_prodRing
  map_smul _ _ := rfl

theorem borelIncl_inv_smul (b : borelSubgroup n) (z : S.Point) :
    borelIncl G n b⁻¹ • borelIncl G n b • z = z := by
  rw [map_inv, inv_smul_smul]

theorem borelIncl_smul_inv (b : borelSubgroup n) (z : S.Point) :
    borelIncl G n b • borelIncl G n b⁻¹ • z = z := by
  rw [map_inv, smul_inv_smul]

/-- The product through the action: `(b, z)` corresponds to `(b z, b)`. -/
def actionEquiv : borelSubgroup n × S.Point ≃ S.Point × borelSubgroup n where
  toFun p := (borelIncl G n p.1 • p.2, p.1)
  invFun q := (q.2, borelIncl G n q.2⁻¹ • q.1)
  left_inv p := Prod.ext rfl (borelIncl_inv_smul S p.1 p.2)
  right_inv q := Prod.ext (borelIncl_smul_inv S q.2 q.1) rfl

theorem actionEquiv_smul (h : EquivGroup G n 2) (p : (borelProduct S).Point) :
    actionEquiv S (h • p) = (restrictHom G n (Fin.succAboveOrderEmb 1) h • (actionEquiv S p).1,
      translate h (actionEquiv S p).2) := Prod.ext (by
  show borelIncl G n (h.2.1 0 * p.1 * (h.2.1 1)⁻¹) • restrictHom G n (innerCopy 1) h • p.2 =
    restrictHom G n (Fin.succAboveOrderEmb 1) h • borelIncl G n p.1 • p.2
  rw [← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul]
  congr 1
  refine Prod.ext (by simp [borelIncl]) (Prod.ext (funext fun k => ?_) (by simp [borelIncl]))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [borelIncl, innerCopy]) rfl

theorem actionEquiv_ring_iff (a : borelSubgroup n × S.Point → ℂ) :
    a ∈ prodRing (borelRing n) S.ring ↔
      (fun q => a ((actionEquiv S).symm q)) ∈ prodRing S.ring (borelRing n) := by
  have hb : ∀ (i : borelSubgroup n → borelSubgroup n)
      (_ : ∀ c ∈ borelRing n, (fun b => c (i b)) ∈ borelRing n), ∀ c ∈ S.ring,
      (fun p : borelSubgroup n × S.Point => c (borelIncl G n (i p.1) • p.2)) ∈
        prodRing (borelRing n) S.ring := fun i hi c hc =>
    comp_prodRing_mem (S.regular_smul c hc)
      (φ := fun p : borelSubgroup n × S.Point => (borelIncl G n (i p.1), p.2))
      (fun d hd => fst_mem_prodRing (hi _ (comp_borelIncl_mem hd))) fun d hd => snd_mem_prodRing hd
  constructor
  · intro ha
    refine comp_prodRing_mem ha
      (φ := fun q : S.Point × borelSubgroup n => (q.2, borelIncl G n q.2⁻¹ • q.1))
      (fun c hc => snd_mem_prodRing hc) fun c hc => ?_
    exact comp_prodRing_mem (hb _ (fun d hd => comp_inv_mem (fun _ h => h) hd) c hc)
      (φ := Prod.swap) (fun d hd => snd_mem_prodRing hd) fun d hd => fst_mem_prodRing hd
  · intro ha
    have e : (fun p : borelSubgroup n × S.Point =>
        a ((actionEquiv S).symm (actionEquiv S p))) = a :=
      funext fun p => congrArg a ((actionEquiv S).symm_apply_apply p)
    rw [← e]
    exact comp_prodRing_mem ha (φ := actionEquiv S) (hb id fun d hd => hd)
      fun c hc => fst_mem_prodRing hc

/-- The action `(b, z) ↦ b z`, a projection that forgets the second copy. -/
def actionProjection : Projection (borelProduct S) S where
  copy := 1
  fibre := translations S
  equiv := actionEquiv S
  equiv_smul := actionEquiv_smul S
  ring_iff := actionEquiv_ring_iff S

/-! ### Left translations -/

section Translate

variable {S} {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The left translate of a form on the product. -/
def leftTranslate (c : borelSubgroup n) (m : Finset (Root n 2) → (borelProduct S).Point → W) :
    Finset (Root n 2) → (borelProduct S).Point → W :=
  fun T z => m T ((extendHom G n 1 (borelIncl G n c))⁻¹ • z)

variable {ρ : Representation ℂ (EquivGroup G n 1) W}

/-- The derivatives along the second copy commute with left translations. -/
theorem lie_leftTranslate (hρ : IsRationalRep R₀ ρ) (c : borelSubgroup n) {a : Root n 2}
    (ha : a.copy = 1) {f : (borelProduct S).Point → W}
    (hf : f ∈ regularMaps (borelProduct S).ring W) :
    (borelProduct S).lie ((forgetBorel S).pullRep ρ) a
        (fun z => f ((extendHom G n 1 (borelIncl G n c))⁻¹ • z)) =
      fun z => (borelProduct S).lie ((forgetBorel S).pullRep ρ) a f
        ((extendHom G n 1 (borelIncl G n c))⁻¹ • z) := by
  let L : ((borelProduct S).Point → W) →ₗ[ℂ] ((borelProduct S).Point → W) :=
    LinearMap.funLeft ℂ W fun z => (extendHom G n 1 (borelIncl G n c))⁻¹ • z
  show _ = L ((borelProduct S).lie ((forgetBorel S).pullRep ρ) a f)
  rw [BorelSpace.lie, BorelSpace.lie, ← curveDeriv_linearMap L
    (curve_mem ((forgetBorel S).isRationalRep_pullRep hρ) a hf)]
  congr 1
  funext t z
  have hc : Commute (rootSubgroup (G := G) a t) (extendHom G n 1 (borelIncl G n c)) := by
    refine Prod.ext (by simp [rootSubgroup, extendHom, borelIncl]) (Prod.ext (funext fun k => ?_)
      (by simp [rootSubgroup, extendHom, borelIncl]))
    fin_cases k <;> simp [rootSubgroup, extendHom, borelIncl, ha]
  show (forgetBorel S).pullRep ρ _ (f (_ • _ • z)) = (forgetBorel S).pullRep ρ _ (f (_ • _ • z))
  rw [← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul, hc.inv_inv.eq]

theorem ext_leftTranslate (c : borelSubgroup n) (a : Root n 2)
    (m : Finset (Root n 2) → (borelProduct S).Point → W) :
    Forms.ext a (leftTranslate c m) = leftTranslate c (Forms.ext a m) := by
  funext T z
  simp only [leftTranslate, Forms.ext_apply]

theorem int_leftTranslate (c : borelSubgroup n) (a : Root n 2)
    (m : Finset (Root n 2) → (borelProduct S).Point → W) :
    Forms.int a (leftTranslate c m) = leftTranslate c (Forms.int a m) :=
  rfl

/-- The Chevalley–Eilenberg differential of the second copy commutes with left translations. -/
theorem ceOn_leftTranslate (hρ : IsRationalRep R₀ ρ) (c : borelSubgroup n)
    {m : Finset (Root n 2) → (borelProduct S).Point → W} (hm : m ∈ (borelProduct S).cochains W) :
    (borelProduct S).ceOn ((forgetBorel S).pullRep ρ) {1} (leftTranslate c m) =
      leftTranslate c ((borelProduct S).ceOn ((forgetBorel S).pullRep ρ) {1} m) := by
  let L : (Finset (Root n 2) → (borelProduct S).Point → W) →+
      (Finset (Root n 2) → (borelProduct S).Point → W) :=
    { toFun := leftTranslate c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hL : ∀ m, leftTranslate c m = L m := fun _ => rfl
  rw [ceOn, ceOn, hL (∑ _ ∈ _, _), map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hlie : (borelProduct S).lieForm ((forgetBorel S).pullRep ρ) a (leftTranslate c m) =
      leftTranslate c ((borelProduct S).lieForm ((forgetBorel S).pullRep ρ) a m) := funext fun U =>
    lie_leftTranslate hρ c (Finset.mem_singleton.1 (Finset.mem_filter.1 ha).2) (hm U)
  rw [map_sub, hlie, ext_leftTranslate, ← hL, ← hL, bracketForm, bracketForm, hL (∑ _, _), map_sum]
  simp only [int_leftTranslate, ext_leftTranslate]
  rfl

theorem restrictHom_borelIncl (c : borelSubgroup n) :
    restrictHom G n (innerCopy 1) (extendHom G n 1 (borelIncl G n c)) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show (1 : Fin 2).insertNth (α := fun _ => borelSubgroup n) 1 (fun _ => c) 1 = 1
  exact Fin.insertNth_apply_same _ _ _

theorem forgetBorel_smul (c : borelSubgroup n) (z : (borelProduct S).Point) :
    (forgetBorel S).toFun ((extendHom G n 1 (borelIncl G n c))⁻¹ • z) =
      (forgetBorel S).toFun z := by
  rw [(forgetBorel S).map_smul, map_inv]
  show (restrictHom G n (innerCopy 1) _)⁻¹ • _ = _
  rw [restrictHom_borelIncl, inv_one, one_smul]

/-- A field pulled back along the map that forgets `b` commutes with left translations. -/
theorem act_leftTranslate (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (c : borelSubgroup n) (m : Finset (Root n 2) → (borelProduct S).Point → W) :
    (borelProduct S).act σ σ' ((forgetBorel S).comap f) (leftTranslate c m) =
      leftTranslate c ((borelProduct S).act σ σ' ((forgetBorel S).comap f) m) := by
  funext T z
  have h : ∀ U, (forgetBorel S).comap f U ((extendHom G n 1 (borelIncl G n c))⁻¹ • z) =
      (forgetBorel S).comap f U z := fun U => by
    by_cases h : ∃ V : Finset (Root n 1), U = V.map (Root.mapCopy (forgetBorel S).copies)
    · obtain ⟨V, rfl⟩ := h
      rw [Morphism.comap, Forms.comap_apply_map]
      exact congrArg (f V) (forgetBorel_smul c z)
    · push Not at h
      rw [Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h]
      rfl
  simp only [act, Forms.mul, leftTranslate, h]

theorem pullRep_extendHom (c : borelSubgroup n) (w : W) :
    (forgetBorel S).pullRep ρ (extendHom G n 1 (borelIncl G n c)) w = w := by
  show ρ (restrictHom G n (innerCopy 1) (extendHom G n 1 (borelIncl G n c))) w = w
  rw [restrictHom_borelIncl, map_one, Module.End.one_apply]

/-- The Borel subgroup acts on the forms on the fibre by left translation. -/
theorem fibreRep_borelIncl (c : borelSubgroup n)
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep ρ)) (V : Finset (Root n 1))
    (y : (actionProjection S).fibre.Point) :
    ((actionProjection S).fibreRep ((forgetBorel S).pullRep ρ) (borelIncl G n c) w).1 V y =
      w.1 V ((extendHom G n 1 (borelIncl G n c))⁻¹ • y) := by
  show (((borelIncl G n c).2.2.2 : ℂ)⁻¹ ^ V.card) • (forgetBorel S).pullRep ρ
    (extendHom G n 1 (borelIncl G n c)) (w.1 V ((extendHom G n 1 (borelIncl G n c))⁻¹ • y)) = _
  rw [pullRep_extendHom]
  simp [borelIncl]

theorem fibreConst_borelIncl (c : borelSubgroup n)
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep ρ)) :
    (actionProjection S).fibreConst ((forgetBorel S).pullRep ρ)
        ((actionProjection S).fibreRep ((forgetBorel S).pullRep ρ) (borelIncl G n c) w) =
      leftTranslate c ((actionProjection S).fibreConst ((forgetBorel S).pullRep ρ) w) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (actionProjection S).copy U V = T :=
    ⟨_, _, Root.join_parts _ T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (actionProjection S).equiv.symm.surjective z
  rw [leftTranslate, Projection.equiv_symm_smul, Projection.fibreConst_join,
    Projection.fibreConst_join, fibreRep_borelIncl]

/-- The field of an operator that commutes with left translations commutes with the Borel
subgroup. -/
theorem pushField_borelIncl {ρ' : Representation ℂ (EquivGroup G n 1) W'} {σ : W →ₗ[ℂ] W}
    {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
    {Q : (Finset (Root n 2) → (borelProduct S).Point → W) →
      Finset (Root n 2) → (borelProduct S).Point → W'}
    (hQ : (actionProjection S).IsFibreOperator ((forgetBorel S).pullRep ρ)
      ((forgetBorel S).pullRep ρ') σ σ' p Q)
    (hc : ∀ c, ∀ m ∈ (borelProduct S).cochains W,
      Q (leftTranslate c m) = leftTranslate c (Q m)) (c : borelSubgroup n) (z : S.Point)
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep ρ)) :
    Projection.pushField hQ ∅ (borelIncl G n c • z)
        ((actionProjection S).fibreRep ((forgetBorel S).pullRep ρ) (borelIncl G n c) w) =
      (actionProjection S).fibreRep ((forgetBorel S).pullRep ρ') (borelIncl G n c)
        (Projection.pushField hQ ∅ z w) := by
  refine Subtype.ext (funext fun V => funext fun y => ?_)
  rw [fibreRep_borelIncl, Projection.pushField_apply, Projection.pushField_apply,
    fibreConst_borelIncl, hc c _ (Projection.fibreConst_mem w), Projection.unflatten,
    Projection.unflatten, leftTranslate, Projection.equiv_symm_smul, map_inv]
  congr 3
  have h : restrictHom G n (Fin.succAboveOrderEmb (1 : Fin 2))
      (extendHom G n 1 (borelIncl G n c)) = borelIncl G n c := restrictHom_extendHom 1 _
  exact Prod.ext ((congrArg (fun g => g⁻¹ • borelIncl G n c • z) h).trans (inv_smul_smul _ z)) rfl

end Translate

/-- An element of `G × B × T_sc` is one of `G × T_sc` times one of `B`. -/
theorem strongIncl_mul_borelIncl (h : EquivGroup G n 1) :
    strongIncl G n 1 (h.1, 1, h.2.2) * borelIncl G n (h.2.1 0) = h := by
  refine Prod.ext (mul_one _) (Prod.ext (funext fun k => ?_) (mul_one _))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  show borelDiag 1 * h.2.1 0 = h.2.1 0
  rw [map_one, one_mul]

section Strict

variable {S} {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- A field whose part without generators is equivariant of degree `p` for the whole group. -/
def IsStrict (ρ : Representation ℂ (EquivGroup G n 1) W)
    (ρ' : Representation ℂ (EquivGroup G n 1) W') (p : ℤ) (f : S.Field W W') : Prop :=
  ∀ h z w, f ∅ (h • z) (ρ h w) = (h.2.2.2 : ℂ) ^ p • ρ' h (f ∅ z w)

variable {ρ : Representation ℂ (EquivGroup G n 1) W} {ρ' : Representation ℂ (EquivGroup G n 1) W'}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ} {f : S.Field W W'}

theorem IsStrict.apply_rep (hf : IsStrict ρ ρ' p f) (h : EquivGroup G n 1) (z : S.Point) (w : W) :
    f ∅ z (ρ h w) = (h.2.2.2 : ℂ) ^ p • ρ' h (f ∅ (h⁻¹ • z) w) := by
  have e := hf h (h⁻¹ • z) w
  rwa [smul_inv_smul] at e

/-- A homogeneous field that commutes with the Borel subgroup is strict. -/
theorem isStrict_of_borelIncl (hf : S.IsHomogeneous ρ σ ρ' σ' p f)
    (hb : ∀ c z w, f ∅ (borelIncl G n c • z) (ρ (borelIncl G n c) w) =
      ρ' (borelIncl G n c) (f ∅ z w)) : IsStrict ρ ρ' p f := fun h z w => by
  have e := hf.equivariant (h.1, 1, h.2.2) ∅ (borelIncl G n (h.2.1 0) • z)
    (ρ (borelIncl G n (h.2.1 0)) w)
  rw [← SemigroupAction.mul_smul, ← Module.End.mul_apply, ← map_mul, hb, ← Module.End.mul_apply,
    ← map_mul, strongIncl_mul_borelIncl] at e
  simpa using e

end Strict

/-! ### The push-forward of a homotopy -/

section Push

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (p : Projection S' S)
  {F : S.Point → ℂ} {X Y : MixedFactorization S' fun z => F (p.toMorphism.toFun z)}
  {f g : X ⟶ Y}

/-- The push-forward of a homotopy. -/
def pushHomotopy {k : S'.Field X.carrier Y.carrier}
    (hk : S'.IsHomogeneous X.rep X.sign Y.rep Y.sign (-1) k) :
    S.Field (p.pushObj X).carrier (p.pushObj Y).carrier :=
  Projection.pushField (p.isFibreOperator_act X.sign_sign hk)

/-- A homotopy pushes forward to a homotopy. -/
theorem act_sub_push {k : S'.Field X.carrier Y.carrier}
    (hk : S'.IsHomogeneous X.rep X.sign Y.rep Y.sign (-1) k)
    (e : ∀ m ∈ S'.cochains X.carrier, S'.act X.sign Y.sign (f.field - g.field) m =
      Y.total (S'.act X.sign Y.sign k m) + S'.act X.sign Y.sign k (X.total m))
    {m : Finset (Root n ℓ) → S.Point → (p.pushObj X).carrier}
    (hm : m ∈ S.cochains (p.pushObj X).carrier) :
    S.act (p.pushObj X).sign (p.pushObj Y).sign ((p.pushMap f).field - (p.pushMap g).field) m =
      (p.pushObj Y).total (S.act (p.pushObj X).sign (p.pushObj Y).sign (pushHomotopy p hk) m) +
        S.act (p.pushObj X).sign (p.pushObj Y).sign (pushHomotopy p hk)
          ((p.pushObj X).total m) := by
  have hKh := Projection.isHomogeneous_pushField X.sign_rep Y.sign_rep
    (p.isFibreOperator_act X.sign_sign hk)
  have hsub : ∀ x y, p.flattenFibre Y.rep (x - y) =
      p.flattenFibre Y.rep x - p.flattenFibre Y.rep y :=
    map_sub (AddMonoidHom.mk' (p.flattenFibre Y.rep) (p.flattenFibre_add Y.rep))
  have hact : ∀ {d : ℤ} {h : S'.Field X.carrier Y.carrier}
      (hh : S'.IsHomogeneous X.rep X.sign Y.rep Y.sign d h)
      {m : Finset (Root n ℓ) → S.Point → (p.pushObj X).carrier}
      (_ : m ∈ S.cochains (p.pushObj X).carrier),
      p.flattenFibre Y.rep (S.act (p.pushObj X).sign (p.pushObj Y).sign
        (Projection.pushField (p.isFibreOperator_act X.sign_sign hh)) m) =
        S'.act X.sign Y.sign h (p.flattenFibre X.rep m) := fun hh _ hm =>
    Projection.flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign
      (p.isFibreOperator_act X.sign_sign hh) hm
  have htot : ∀ {Z : MixedFactorization S' fun z => F (p.toMorphism.toFun z)}
      {m : Finset (Root n ℓ) → S.Point → (p.pushObj Z).carrier}
      (_ : m ∈ S.cochains (p.pushObj Z).carrier),
      p.flattenFibre Z.rep ((p.pushObj Z).total m) = Z.total (p.flattenFibre Z.rep m) :=
    fun hm => p.flatten_total _ hm
  have hm' := p.flatten_mem_cochains X.rep hm
  refine p.flattenFibre_injective Y.rep ?_
  rw [sub_act]
  exact ((hsub _ _).trans (congrArg₂ (· - ·) (hact f.homogeneous hm) (hact g.homogeneous hm))).trans
    (((sub_act _ _ _).symm.trans (e _ hm')).trans ((congrArg₂ (· + ·)
      ((congrArg Y.total (hact hk hm)).symm.trans (htot (act_mem_cochains hKh.regular hm)).symm)
      ((congrArg _ (htot hm)).symm.trans
        (hact hk ((p.pushObj X).total_mem_cochains hm)).symm)).trans
      (p.flattenFibre_add Y.rep _ _).symm))

end Push

/-! ### The strict form of a factorization -/

variable {S} (P : MixedFactorization S fun _ => 0)

/-- The factorization pulled back to the product with the Borel subgroup and pushed forward by the
action, with the derived quotient by the second copy: a weakly equivariant factorization of zero
made strictly equivariant. -/
def strictObj : MixedFactorization S fun _ => 0 :=
  (actionProjection S).pushObj (F := fun _ => 0) ((forgetBorel S).pullbackObj P)

/-- The differential of the strict form is equivariant for the whole group. -/
theorem isStrict_strictObj : IsStrict (strictObj P).rep (strictObj P).rep 1 (strictObj P).diff :=
  isStrict_of_borelIncl (strictObj P).homogeneous fun c => pushField_borelIncl
    ((actionProjection S).isFibreOperator_inner ((forgetBorel S).pullbackObj P).rational P.sign_sign
      ((forgetBorel S).pullbackObj P).sign_rep ((forgetBorel S).pullbackObj P).homogeneous)
    (fun c _ hm => congrArg₂ (· + ·) (ceOn_leftTranslate P.rational c hm)
      (act_leftTranslate P.sign P.sign P.diff c _)) c

section Field

variable {P} {Q : MixedFactorization S fun _ => 0} {d : ℤ}
  {f : S.Field P.carrier Q.carrier}

/-- The strict form of a map. -/
def strictMap (f : P ⟶ Q) : strictObj P ⟶ strictObj Q :=
  (actionProjection S).push.map ((forgetBorel S).pullbackMap f)

theorem strictMap_id : strictMap (𝟙 P) = 𝟙 (strictObj P) :=
  (congrArg (actionProjection S).pushMap ((forgetBorel S).pullback.map_id P)).trans
    ((actionProjection S).pushMap_id (F := fun _ => 0) ((forgetBorel S).pullbackObj P))

theorem strictMap_comp {R : MixedFactorization S fun _ => 0} (f : P ⟶ Q) (g : Q ⟶ R) :
    strictMap (f ≫ g) = strictMap f ≫ strictMap g :=
  (congrArg (actionProjection S).pushMap ((forgetBorel S).pullback.map_comp f g)).trans
    ((actionProjection S).pushMap_comp (F := fun _ => 0) ((forgetBorel S).pullbackMap f)
      ((forgetBorel S).pullbackMap g))

/-- The field on the strict forms given by a field. -/
def strictField (hf : S.IsHomogeneous P.rep P.sign Q.rep Q.sign d f) :
    S.Field (strictObj P).carrier (strictObj Q).carrier :=
  Projection.pushField ((actionProjection S).isFibreOperator_act P.sign_sign
    ((forgetBorel S).isHomogeneous_comap hf))

theorem isHomogeneous_strictField (hf : S.IsHomogeneous P.rep P.sign Q.rep Q.sign d f) :
    S.IsHomogeneous (strictObj P).rep (strictObj P).sign (strictObj Q).rep (strictObj Q).sign d
      (strictField hf) :=
  Projection.isHomogeneous_pushField ((forgetBorel S).pullbackObj P).sign_rep
    ((forgetBorel S).pullbackObj Q).sign_rep _

/-- The field on the strict forms is equivariant for the whole group. -/
theorem isStrict_strictField (hf : S.IsHomogeneous P.rep P.sign Q.rep Q.sign d f) :
    IsStrict (strictObj P).rep (strictObj Q).rep d (strictField hf) :=
  isStrict_of_borelIncl (isHomogeneous_strictField hf) fun c => pushField_borelIncl
    ((actionProjection S).isFibreOperator_act P.sign_sign ((forgetBorel S).isHomogeneous_comap hf))
    (fun c m _ => act_leftTranslate P.sign Q.sign f c m) c

/-- The strict forms of homotopic maps are homotopic. -/
theorem act_sub_strict {f g : P ⟶ Q} {k : S.Field P.carrier Q.carrier}
    (hk : S.IsHomogeneous P.rep P.sign Q.rep Q.sign (-1) k)
    (e : ∀ m ∈ S.cochains P.carrier, S.act P.sign Q.sign (f.field - g.field) m =
      Q.total (S.act P.sign Q.sign k m) + S.act P.sign Q.sign k (P.total m))
    {m : Finset (Root n 1) → S.Point → (strictObj P).carrier}
    (hm : m ∈ S.cochains (strictObj P).carrier) :
    S.act (strictObj P).sign (strictObj Q).sign ((strictMap f).field - (strictMap g).field) m =
      (strictObj Q).total (S.act (strictObj P).sign (strictObj Q).sign (strictField hk) m) +
        S.act (strictObj P).sign (strictObj Q).sign (strictField hk) ((strictObj P).total m) :=
  act_sub_push (actionProjection S) ((forgetBorel S).isHomogeneous_comap hk)
    (fun _ => (forgetBorel S).act_sub_pullback hk e) hm

end Field

end FurtherTheory
