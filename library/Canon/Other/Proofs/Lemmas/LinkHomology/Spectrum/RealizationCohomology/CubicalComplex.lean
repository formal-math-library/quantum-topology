import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.ChainsBelowHomology
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The cubical complex of a realisation and the cube complex of a cube functor

A realisation has one cube for each chain of objects below a vertex and each element of the functor
there, with its faces either shorter chains or, through the span of an edge, cubes of lower
vertices. The fundamental chains below the vertices map the complex of the functor on the cube
into this complex and induce an isomorphism on homology.
-/

noncomputable section

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex
open scoped Classical

variable {n k : ℕ} {F : BurnsideCubeFunctor n}

/-- The image of an element under the span of a morphism, counted with multiplicities. -/
def edgeImage {u w : CubeVertex n} (h : w < u) (x : F.obj u) : F.obj w →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun y =>
    (Nat.card {a : F.hom _ _ h // F.src a = x ∧ F.tgt a = y} : ℤ)

theorem edgeImage_apply {u w : CubeVertex n} (h : w < u) (x : F.obj u) (y : F.obj w) :
    edgeImage h x y = Nat.card {a : F.hom _ _ h // F.src a = x ∧ F.tgt a = y} :=
  rfl

/-- The cubes of dimension `q` of a realisation: a vertex, a chain below it with `q - k` elements
and an element of the functor at the vertex. -/
abbrev CubeIndex (F : BurnsideCubeFunctor n) (k q : ℕ) : Type :=
  {z : Σ (v : CubeVertex n) (m : ℕ), Chain (CubePlus.vertex v) m × F.obj v // z.2.1 + k = q}

/-- The cube of a chain and an element. -/
def CubeIndex.mk {v : CubeVertex n} {m q : ℕ} (c : Chain (CubePlus.vertex v) m) (x : F.obj v)
    (h : m + k = q) : CubeIndex F k q :=
  ⟨⟨v, m, c, x⟩, h⟩

/-- The cubes at the end of the edge from a vertex to the first object of a chain. -/
def dropValue {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q) :
    ∀ {a : CubePlus n}, a < CubePlus.vertex v → Chain a m → (CubeIndex F k q →₀ ℤ)
  | none, _, _ => 0
  | some w, ha, c =>
    Finsupp.mapDomain (fun y => CubeIndex.mk (v := w) c y h)
      (edgeImage (CubePlus.vertex_lt_vertex.1 ha) x)

/-- The boundary of a cube. -/
def cubicalBoundaryValue (q : ℕ) : CubeIndex F k (q + 1) → (CubeIndex F k q →₀ ℤ)
  | ⟨⟨_, 0, _, _⟩, _⟩ => 0
  | ⟨⟨_, m + 1, c, x⟩, h⟩ =>
    (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) •
      Finsupp.single (CubeIndex.mk (c.erase i) x (Nat.succ_injective ((Nat.succ_add m k).symm.trans
        h))) 1) -
      dropValue x (Nat.succ_injective ((Nat.succ_add m k).symm.trans h)) (c.2.1 0) c.tail

/-- The differential of the cubical complex of a realisation. -/
def cubicalBoundary (F : BurnsideCubeFunctor n) (k q : ℕ) :
    (CubeIndex F k (q + 1) →₀ ℤ) →+ (CubeIndex F k q →₀ ℤ) :=
  ofValues (cubicalBoundaryValue q)

/-- The elements of the functor at the vertices of weight `q - k`. -/
abbrev VertexIndex (F : BurnsideCubeFunctor n) (k q : ℕ) : Type :=
  {z : Σ v : CubeVertex n, F.obj v // (vertexState z.1).card + k = q}

theorem card_clearBit_add {v : CubeVertex n} {q : ℕ} (h : (vertexState v).card + k = q + 1)
    (i : {i // i ∈ vertexState v}) : (vertexState (clearBit v i)).card + k = q := by
  have := card_clearBit i.2
  omega

/-- The differential of the complex of the functor on the cube: minus the signed sum over the
edges down from a vertex. -/
def vertexBoundaryValue (q : ℕ) (z : VertexIndex F k (q + 1)) : VertexIndex F k q →₀ ℤ :=
  -∑ i : {i // i ∈ vertexState z.1.1}, edgeSign z.1.1 i •
    Finsupp.mapDomain (fun y => (⟨⟨clearBit z.1.1 i, y⟩, card_clearBit_add z.2 i⟩ :
      VertexIndex F k q)) (edgeImage (clearBit_lt i.2) z.1.2)

/-- The differential of the complex of the functor on the cube. -/
def vertexBoundary (F : BurnsideCubeFunctor n) (k q : ℕ) :
    (VertexIndex F k (q + 1) →₀ ℤ) →+ (VertexIndex F k q →₀ ℤ) :=
  ofValues (vertexBoundaryValue q)

/-- The chains below a vertex, times an element there, as cubes. -/
def cubesOver {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q) :
    (Chain (CubePlus.vertex v) m →₀ ℤ) →+ (CubeIndex F k q →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun c => CubeIndex.mk c x h

theorem cubesOver_single {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q)
    (c : Chain (CubePlus.vertex v) m) (t : ℤ) :
    cubesOver x h (Finsupp.single c t) = Finsupp.single (CubeIndex.mk c x h) t :=
  Finsupp.mapDomain_single

/-- The cubes at the end of the edge to the first object, on combinations of chains. -/
def dropHom {v : CubeVertex n} (x : F.obj v) {a : CubePlus n} (ha : a < CubePlus.vertex v)
    {m q : ℕ} (h : m + k = q) : (Chain a m →₀ ℤ) →+ (CubeIndex F k q →₀ ℤ) :=
  ofValues fun c => dropValue x h ha c

theorem dropHom_single {v : CubeVertex n} (x : F.obj v) {a : CubePlus n}
    (ha : a < CubePlus.vertex v) {m q : ℕ} (h : m + k = q) (c : Chain a m) (t : ℤ) :
    dropHom x ha h (Finsupp.single c t) = t • dropValue x h ha c :=
  ofValues_single _ c t

theorem dropHom_star {v : CubeVertex n} (x : F.obj v)
    (ha : (CubePlus.star : CubePlus n) < CubePlus.vertex v) {m q : ℕ} (h : m + k = q)
    (y : Chain CubePlus.star m →₀ ℤ) : dropHom x ha h y = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single c t =>
    rw [dropHom_single]
    exact smul_zero t

theorem dropHom_vertex {v w : CubeVertex n} (x : F.obj v)
    (ha : CubePlus.vertex w < CubePlus.vertex v) {m q : ℕ} (h : m + k = q)
    (y : Chain (CubePlus.vertex w) m →₀ ℤ) :
    dropHom x ha h y = (edgeImage (CubePlus.vertex_lt_vertex.1 ha) x).sum
      fun z t => t • cubesOver z h y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz, Finsupp.sum_add]
  | single c t =>
    rw [dropHom_single]
    show t • Finsupp.mapDomain _ _ = _
    rw [Finsupp.mapDomain, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun z _ => ?_
    rw [cubesOver_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      mul_comm]

theorem cubicalBoundary_single {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q)
    (h' : m + 1 + k = q + 1) (c : Chain (CubePlus.vertex v) (m + 1)) :
    cubicalBoundary F k q (Finsupp.single (CubeIndex.mk c x h') 1) =
      cubesOver x h (faceSum _ m (Finsupp.single c 1)) - dropHom x (c.2.1 0) h
        (Finsupp.single c.tail 1) := by
  rw [cubicalBoundary, ofValues_single, one_smul, faceSum_single, map_sum, dropHom_single, one_smul]
  simp only [map_zsmul, cubesOver_single]
  rfl

theorem cubicalBoundary_cubesOver_zero {v : CubeVertex n} (x : F.obj v) {q : ℕ}
    (h : 0 + k = q + 1) (y : Chain (CubePlus.vertex v) 0 →₀ ℤ) :
    cubicalBoundary F k q (cubesOver x h y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single c t =>
    rw [cubesOver_single, cubicalBoundary, ofValues_single]
    exact smul_zero t

theorem cubesOver_fund_congr {v : CubeVertex n} (x : F.obj v) {m m' q : ℕ} (e : m = m')
    (h : m + k = q) (h' : m' + k = q) :
    cubesOver x h (fund m (CubePlus.vertex v)) = cubesOver x h' (fund m' (CubePlus.vertex v)) := by
  subst e
  rfl

theorem cubicalBoundary_prependHom {v : CubeVertex n} (x : F.obj v) {a : CubePlus n}
    (ha : a < CubePlus.vertex v) {m q : ℕ} (h : m + k = q) (h' : m + 1 + k = q + 1)
    (y : Chain a m →₀ ℤ) :
    cubicalBoundary F k q (cubesOver x h' (prependHom ha m y)) =
      cubesOver x h (faceSum _ m (prependHom ha m y)) - dropHom x ha h y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, hy, hz]
    abel
  | single c t =>
    rw [← Finsupp.smul_single_one c t]
    simp only [map_zsmul, prependHom_single, cubesOver_single]
    rw [cubicalBoundary_single x h h', zsmul_sub]
    rfl

/-- The fundamental chains as a map from the complex of the functor to the cubical complex. -/
def fundMap (F : BurnsideCubeFunctor n) (k q : ℕ) :
    (VertexIndex F k q →₀ ℤ) →+ (CubeIndex F k q →₀ ℤ) :=
  ofValues fun z => cubesOver z.1.2 z.2 (fund _ (CubePlus.vertex z.1.1))

theorem fundMap_single {q : ℕ} (z : VertexIndex F k q) (t : ℤ) :
    fundMap F k q (Finsupp.single z t) =
      t • cubesOver z.1.2 z.2 (fund _ (CubePlus.vertex z.1.1)) :=
  ofValues_single _ z t

theorem cubicalBoundary_fundMap_single {q : ℕ} (z : VertexIndex F k (q + 1)) :
    cubicalBoundary F k q (fundMap F k (q + 1) (Finsupp.single z 1)) =
      fundMap F k q (vertexBoundaryValue q z) := by
  obtain ⟨⟨v, x⟩, hz⟩ := z
  rw [fundMap_single, one_smul]
  dsimp only [vertexBoundaryValue]
  obtain hp | ⟨p, hp⟩ : (vertexState v).card = 0 ∨ ∃ p, (vertexState v).card = p + 1 :=
    (Nat.eq_zero_or_eq_succ_pred _).imp_right fun e => ⟨_, e⟩
  · rw [Finset.univ_eq_empty_iff.2 ⟨fun i => Finset.notMem_empty i.1
      (Finset.card_eq_zero.1 hp ▸ i.2)⟩, Finset.sum_empty, neg_zero, map_zero]
    dsimp only at hz
    rw [cubesOver_fund_congr x hp _ (show 0 + k = q + 1 by omega)]
    exact cubicalBoundary_cubesOver_zero x _ _
  have hq : p + k = q := by dsimp only at hz; omega
  have hfund : fund (p + 1) (CubePlus.vertex v) =
      (∑ i : {i // i ∈ vertexState v}, edgeSign v i •
        prependHom (CubePlus.vertex_lt_vertex.2 (clearBit_lt i.2)) p
          (fund p (CubePlus.vertex (clearBit v i)))) -
      cubeToChains (CubePlus.vertex v) (p + 1) (if (vertexState v).card = 1 then
        Finsupp.single (some CubePlus.star) 1 else 0) := by
    show cubeToChains (CubePlus.vertex v) (p + 1) (cubeBoundary _) = _
    rw [cubeBoundary_vertex (by omega), map_sub, map_sum, ← Finset.sum_attach]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, cubeToChains_some (CubePlus.vertex_lt_vertex.2 (clearBit_lt i.2))]
  have hstar : cubicalBoundary F k q (cubesOver x (show p + 1 + k = q + 1 by omega)
      (cubeToChains (CubePlus.vertex v) (p + 1) (if (vertexState v).card = 1 then
        Finsupp.single (some CubePlus.star) 1 else 0))) =
      cubesOver x hq (faceSum _ p (cubeToChains (CubePlus.vertex v) (p + 1)
        (if (vertexState v).card = 1 then Finsupp.single (some CubePlus.star) 1 else 0))) := by
    split_ifs with h1
    · have hlt : (CubePlus.star : CubePlus n) < CubePlus.vertex v := by
        refine lt_of_le_of_ne (.inr ⟨rfl, fun w hw hw0 => ?_⟩) fun e => nomatch e
        cases hw
        rw [vertexState_eq_empty_iff.2 hw0, Finset.card_empty] at h1
        exact absurd h1 Nat.zero_ne_one
      rw [cubeToChains_some hlt, cubicalBoundary_prependHom x hlt hq, dropHom_star, sub_zero]
    · simp
  have hface : faceSum _ p (fund (p + 1) (CubePlus.vertex v)) = 0 := faceSum_fund hp
  calc cubicalBoundary F k q (cubesOver x hz (fund _ (CubePlus.vertex v)))
      = cubicalBoundary F k q (cubesOver x (show p + 1 + k = q + 1 by omega)
          (fund (p + 1) (CubePlus.vertex v))) :=
        congrArg _ (cubesOver_fund_congr x hp _ _)
    _ = cubesOver x hq (faceSum _ p (fund (p + 1) (CubePlus.vertex v))) -
        ∑ i : {i // i ∈ vertexState v}, edgeSign v i •
          dropHom x (CubePlus.vertex_lt_vertex.2 (clearBit_lt i.2)) hq
            (fund p (CubePlus.vertex (clearBit v i))) := by
        rw [hfund]
        simp only [map_sub, map_sum, map_zsmul, cubicalBoundary_prependHom x _ hq, hstar,
          zsmul_sub, Finset.sum_sub_distrib]
        abel
    _ = _ := by
        rw [hface, map_zero, zero_sub, map_neg, map_sum]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_zsmul, dropHom_vertex]
        refine congrArg (edgeSign v i • ·) ?_
        rw [Finsupp.mapDomain, map_finsuppSum]
        refine Finsupp.sum_congr fun y _ => ?_
        rw [fundMap_single]
        exact congrArg _ (cubesOver_fund_congr y (by
          have := card_clearBit i.2; dsimp only; omega) _ _)

theorem cubicalBoundary_fundMap {q : ℕ} (s : VertexIndex F k (q + 1) →₀ ℤ) :
    cubicalBoundary F k q (fundMap F k (q + 1) s) = fundMap F k q (vertexBoundary F k q s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single z t =>
    rw [← Finsupp.smul_single_one z t]
    simp only [map_zsmul]
    rw [cubicalBoundary_fundMap_single, vertexBoundary, ofValues_single, one_smul]

theorem cubesOver_mk_injective {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q) :
    Function.Injective fun c : Chain (CubePlus.vertex v) m =>
      (CubeIndex.mk c x h : CubeIndex F k q) := fun c c' e => by
  have := congrArg Subtype.val e
  simp only [CubeIndex.mk, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, and_true] at this
  exact this

/-- The part of a combination of cubes over a vertex and an element. -/
def cubesPart {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q) :
    (CubeIndex F k q →₀ ℤ) →+ (Chain (CubePlus.vertex v) m →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (cubesOver_mk_injective x h)

theorem cubesPart_apply {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q)
    (y : CubeIndex F k q →₀ ℤ) (c : Chain (CubePlus.vertex v) m) :
    cubesPart x h y c = y (CubeIndex.mk c x h) :=
  rfl

theorem cubesPart_cubesOver {v : CubeVertex n} (x : F.obj v) {m q : ℕ} (h : m + k = q)
    (y : Chain (CubePlus.vertex v) m →₀ ℤ) : cubesPart x h (cubesOver x h y) = y :=
  Finsupp.ext fun c => Finsupp.mapDomain_apply (cubesOver_mk_injective x h) y c

theorem cubesPart_cubesOver_of_ne {v w : CubeVertex n} {x : F.obj v} {x' : F.obj w}
    (hne : (⟨v, x⟩ : Σ v, F.obj v) ≠ ⟨w, x'⟩) {m m' q : ℕ} (h : m + k = q) (h' : m' + k = q)
    (y : Chain (CubePlus.vertex w) m' →₀ ℤ) : cubesPart x h (cubesOver x' h' y) = 0 :=
  Finsupp.ext fun c => by
    rw [cubesPart_apply, Finsupp.zero_apply]
    refine Finsupp.mapDomain_of_notMem_range y _ ?_
    rintro ⟨c', e⟩
    exact hne (congrArg (fun z : CubeIndex F k q => (⟨z.1.1, z.1.2.2.2⟩ : Σ v, F.obj v)) e).symm

theorem cubesOver_apply_of_ne {v : CubeVertex n} {x : F.obj v} {m q : ℕ} (h : m + k = q)
    (y : Chain (CubePlus.vertex v) m →₀ ℤ) {z : CubeIndex F k q}
    (hne : (⟨v, x⟩ : Σ v, F.obj v) ≠ ⟨z.1.1, z.1.2.2.2⟩) : cubesOver x h y z = 0 :=
  Finsupp.mapDomain_of_notMem_range y z fun ⟨c, e⟩ => hne (by rw [← e]; rfl)

/-- The weight of the vertex of a cube. -/
def cubeLevel (q : ℕ) (z : CubeIndex F k q) : ℕ := (vertexState z.1.1).card

theorem cubesOver_mem {v : CubeVertex n} (x : F.obj v) {m q r : ℕ} (h : m + k = q)
    (hv : (vertexState v).card < r) (y : Chain (CubePlus.vertex v) m →₀ ℤ) :
    cubesOver x h y ∈ levelGroup (cubeLevel q) r :=
  mem_levelGroup.2 fun z hz => cubesOver_apply_of_ne h y fun e => by
    rw [Sigma.ext_iff] at e
    change r ≤ (vertexState z.1.1).card at hz
    rw [← show v = z.1.1 from e.1] at hz
    omega

theorem dropHom_mem {v : CubeVertex n} (x : F.obj v) {a : CubePlus n}
    (ha : a < CubePlus.vertex v) {m q : ℕ} (h : m + k = q) (y : Chain a m →₀ ℤ) :
    dropHom x ha h y ∈ levelGroup (cubeLevel q) (vertexState v).card := by
  obtain rfl | ⟨w, rfl⟩ := eq_star_or_vertex a
  · rw [dropHom_star]
    exact zero_mem _
  · rw [dropHom_vertex]
    exact sum_mem fun z _ => zsmul_mem (cubesOver_mem z h (weight_lt_of_lt ha) y) _

theorem cubicalBoundary_cubesOver_sub_mem {v : CubeVertex n} (x : F.obj v) {m q : ℕ}
    (h : m + k = q) (h' : m + 1 + k = q + 1) (y : Chain (CubePlus.vertex v) (m + 1) →₀ ℤ) :
    cubicalBoundary F k q (cubesOver x h' y) - cubesOver x h (faceSum _ m y) ∈
      levelGroup (cubeLevel q) (vertexState v).card := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hy hz
  | single c t =>
    rw [← Finsupp.smul_single_one c t]
    simp only [map_zsmul, cubesOver_single, ← zsmul_sub]
    rw [cubicalBoundary_single x h h', sub_right_comm, sub_self, zero_sub]
    exact zsmul_mem (neg_mem (dropHom_mem x _ h _)) t

theorem cubicalBoundary_level (q : ℕ) (z : CubeIndex F k (q + 1)) :
    cubicalBoundary F k q (Finsupp.single z 1) ∈
      levelGroup (cubeLevel q) (cubeLevel (q + 1) z + 1) := by
  obtain ⟨⟨v, m, c, x⟩, h⟩ := z
  rcases m with - | m
  · rw [cubicalBoundary, ofValues_single, one_smul]
    exact zero_mem _
  have h0 : m + k = q := by dsimp only at h; omega
  rw [show (⟨⟨v, m + 1, c, x⟩, h⟩ : CubeIndex F k (q + 1)) = CubeIndex.mk c x h from rfl,
    cubicalBoundary_single x h0 h]
  refine sub_mem (cubesOver_mem x h0 (Nat.lt_succ_self _) _) ?_
  exact mem_levelGroup.2 fun w hw =>
    mem_levelGroup.1 (dropHom_mem x (c.2.1 0) h0 _) w (le_trans (Nat.le_succ _) hw)

theorem fundMap_part {q : ℕ} (z : VertexIndex F k q) (s : VertexIndex F k q →₀ ℤ) :
    cubesPart z.1.2 z.2 (fundMap F k q s) = s z • fund _ (CubePlus.vertex z.1.1) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht, add_smul]
  | single w t =>
    rw [fundMap_single, map_zsmul]
    rcases eq_or_ne w z with rfl | hne
    · rw [cubesPart_cubesOver, Finsupp.single_eq_same]
    · rw [cubesPart_cubesOver_of_ne (fun e => hne (Subtype.ext e.symm)), smul_zero,
        Finsupp.single_eq_of_ne hne.symm, zero_smul]

theorem fund_smul_eq_zero {v : CubeVertex n} {t : ℤ}
    (h : t • fund (vertexState v).card (CubePlus.vertex v) = 0) : t = 0 :=
  (hasFundamentalClass (CubePlus.vertex v)).inj t ⟨0, by rw [map_zero]; exact h.symm⟩

theorem fundMap_injective (q : ℕ) : Function.Injective (fundMap F k q) :=
  (injective_iff_map_eq_zero _).2 fun s hs => Finsupp.ext fun z =>
    fund_smul_eq_zero (by rw [← fundMap_part, hs, map_zero])

theorem vertexBoundary_vertexBoundary
    (hdd : ∀ q x, cubicalBoundary F k q (cubicalBoundary F k (q + 1) x) = 0)
    (q : ℕ) (s : VertexIndex F k (q + 1 + 1) →₀ ℤ) :
    vertexBoundary F k q (vertexBoundary F k (q + 1) s) = 0 :=
  fundMap_injective q (by
    rw [← cubicalBoundary_fundMap, ← cubicalBoundary_fundMap, hdd, map_zero])

variable (hdd : ∀ q x, cubicalBoundary F k q (cubicalBoundary F k (q + 1) x) = 0)

/-- The cubical complex of a realisation. -/
abbrev cubicalComplex : ElementComplex := ofBasis (cubicalBoundary F k) hdd

/-- The complex of the functor on the cube, placed from degree `k`. -/
abbrev vertexComplex : ElementComplex :=
  ofBasis (vertexBoundary F k) (vertexBoundary_vertexBoundary hdd)

/-- The fundamental chains as a map of complexes. -/
def fundHom : Hom (vertexComplex hdd) (cubicalComplex hdd) where
  f := fundMap F k
  comm i j s := by
    rcases eq_or_ne (j + 1) i with rfl | h
    · rw [ofBasis_d, ofBasis_d]
      exact (cubicalBoundary_fundMap s).symm
    · rw [(vertexComplex hdd).shape i j h, (cubicalComplex hdd).shape i j h]
      exact map_zero _

theorem exists_eq_length_add {q : ℕ} {y : CubeIndex F k q →₀ ℤ} (hy : y ≠ 0) :
    ∃ m, m + k = q := by
  obtain ⟨z, -⟩ := Finsupp.support_nonempty_iff.2 hy
  exact ⟨_, z.2⟩

/-- The elements over the vertices of weight `r`. -/
abbrev VertexLayer (F : BurnsideCubeFunctor n) (r : ℕ) : Type :=
  {z : Σ v : CubeVertex n, F.obj v // (vertexState z.1).card = r}

theorem sub_sum_cubesPart_mem {r : ℕ} [Fintype (VertexLayer F r)] {m q : ℕ} (h : m + k = q)
    {y : CubeIndex F k q →₀ ℤ} (hy : y ∈ levelGroup (cubeLevel q) (r + 1)) :
    y - ∑ l : VertexLayer F r, cubesOver l.1.2 h (cubesPart l.1.2 h y) ∈
      levelGroup (cubeLevel q) r := by
  refine mem_levelGroup.2 fun z hz => ?_
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  obtain ⟨⟨v, m', c, x⟩, hm'⟩ := z
  obtain rfl : m' = m := by dsimp only at hm'; omega
  rcases eq_or_ne (vertexState v).card r with e | e
  · rw [Finset.sum_eq_single ⟨⟨v, x⟩, e⟩ (fun l _ hl => ?_) (by simp)]
    · exact sub_eq_zero.2 (Finsupp.mapDomain_apply (cubesOver_mk_injective x h)
        (cubesPart x h y) c).symm
    · exact cubesOver_apply_of_ne h _ fun e' => hl (Subtype.ext e')
  · rw [mem_levelGroup.1 hy _ (lt_of_le_of_ne hz e.symm),
      Finset.sum_eq_zero fun l _ => ?_, sub_zero]
    exact cubesOver_apply_of_ne h _ fun e' => e (by
      rw [← show l.1.1 = v from (Sigma.ext_iff.1 e').1]; exact l.2)

theorem cubesPart_eq_zero {v : CubeVertex n} (x : F.obj v) {m q r : ℕ} (h : m + k = q)
    (hv : (vertexState v).card = r) {y : CubeIndex F k q →₀ ℤ}
    (hy : y ∈ levelGroup (cubeLevel q) r) : cubesPart x h y = 0 := Finsupp.ext fun _ =>
  mem_levelGroup.1 hy _ hv.ge

theorem cubesPart_cubicalBoundary {v : CubeVertex n} (x : F.obj v) {m q r : ℕ} (h : m + k = q)
    (hv : (vertexState v).card = r) (h' : m + 1 + k = q + 1)
    {y : CubeIndex F k (q + 1) →₀ ℤ} (hy : y ∈ levelGroup (cubeLevel (q + 1)) (r + 1)) :
    cubesPart x h (cubicalBoundary F k q y) = faceSum _ m (cubesPart x h' y) := by
  have := Fintype.ofFinite (VertexLayer F r)
  have hlow : ∀ w, w ∈ levelGroup (cubeLevel (q + 1)) r →
      cubesPart x h (cubicalBoundary F k q w) = 0 := fun w hw =>
    cubesPart_eq_zero x h hv (map_mem_of_mem_supportedOn (cubicalBoundary F k q)
      (H := levelGroup (cubeLevel q) r) (fun z hz => mem_levelGroup.2 fun u hu =>
        mem_levelGroup.1 (cubicalBoundary_level q z) u (le_trans hz hu)) hw)
  have hpart : ∀ l : VertexLayer F r,
      cubesPart x h (cubicalBoundary F k q (cubesOver l.1.2 h' (cubesPart l.1.2 h' y))) =
        cubesPart x h (cubesOver l.1.2 h (faceSum _ m (cubesPart l.1.2 h' y))) := fun l => by
    have hl := cubesPart_eq_zero x h hv
      (l.2 ▸ cubicalBoundary_cubesOver_sub_mem l.1.2 h h' (cubesPart l.1.2 h' y))
    rwa [map_sub, sub_eq_zero] at hl
  conv_lhs => rw [← sub_add_cancel y (∑ l : VertexLayer F r, cubesOver l.1.2 h'
    (cubesPart l.1.2 h' y)), map_add, map_add, hlow _ (sub_sum_cubesPart_mem h' hy), zero_add,
    map_sum, map_sum]
  rw [Finset.sum_eq_single ⟨⟨v, x⟩, hv⟩ (fun l _ hl => ?_) (by simp), hpart, cubesPart_cubesOver]
  rw [hpart, cubesPart_cubesOver_of_ne]
  exact fun e => hl (Subtype.ext e.symm)

theorem exists_sub_fundMap_mem {r q : ℕ} (hk : ∃ m, m + k = q) {y : CubeIndex F k q →₀ ℤ}
    (hy : y ∈ levelGroup (cubeLevel q) (r + 1))
    (hdy : ∀ q', q = q' + 1 → ∀ y' : CubeIndex F k (q' + 1) →₀ ℤ, HEq y y' →
      cubicalBoundary F k q' y' ∈ levelGroup (cubeLevel q') r) :
    ∃ s ∈ levelGroup (fun z : VertexIndex F k q => (vertexState z.1.1).card) (r + 1),
      ∃ b ∈ levelGroup (cubeLevel (q + 1)) (r + 1),
        y - fundMap F k q s - cubicalBoundary F k q b ∈ levelGroup (cubeLevel q) r := by
  have := Fintype.ofFinite (VertexLayer F r)
  obtain ⟨m, h⟩ := hk
  have hcyc : ∀ l : VertexLayer F r,
      (chainComplex (CubePlus.vertex l.1.1)).IsCycle (cubesPart l.1.2 h y) := by
    intro l
    rcases m with - | m
    · exact isCycle_degree_zero _
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨m + k, by omega⟩
    refine isCycle_ofBasis_succ.2 ?_
    rw [← cubesPart_cubicalBoundary l.1.2 (show m + k = q' by omega) l.2 h hy]
    exact cubesPart_eq_zero _ _ l.2 (hdy q' rfl y HEq.rfl)
  choose t ht b hb using fun l : VertexLayer F r =>
    (hasFundamentalClass (CubePlus.vertex l.1.1)).surj m _ (hcyc l)
  refine ⟨∑ l : VertexLayer F r, if e : (vertexState l.1.1).card + k = q then
      Finsupp.single ⟨l.1, e⟩ (t l) else 0, sum_mem fun l _ => ?_,
    ∑ l : VertexLayer F r, cubesOver l.1.2 (show m + 1 + k = q + 1 by omega) (b l),
    sum_mem fun l _ => cubesOver_mem _ _ (by rw [l.2]; exact Nat.lt_succ_self r) _, ?_⟩
  · split_ifs
    · exact single_mem_supportedOn (P := fun z : VertexIndex F k q =>
        (vertexState z.1.1).card < r + 1) (l.2.trans_lt (Nat.lt_succ_self r)) _
    · exact zero_mem _
  have e : ∀ l : VertexLayer F r, fundMap F k q
      (if e : (vertexState l.1.1).card + k = q then Finsupp.single ⟨l.1, e⟩ (t l) else 0) =
      cubesOver l.1.2 h (t l • fund m (CubePlus.vertex l.1.1)) := fun l => by
    rcases eq_or_ne (t l) 0 with h0 | h0
    · simp [h0]
    obtain rfl : m = (vertexState l.1.1).card := ht l h0
    rw [dif_pos h, fundMap_single, map_zsmul]
  have hlow : ∀ l : VertexLayer F r, cubicalBoundary F k q (cubesOver l.1.2
      (show m + 1 + k = q + 1 by omega) (b l)) - cubesOver l.1.2 h (cubesPart l.1.2 h y -
        t l • fund m (CubePlus.vertex l.1.1)) ∈ levelGroup (cubeLevel q) r := fun l => by
    have := cubicalBoundary_cubesOver_sub_mem l.1.2 h (show m + 1 + k = q + 1 by omega) (b l)
    rw [hb, l.2] at this
    exact this
  have hmem := sub_mem (sub_sum_cubesPart_mem h hy)
    (sum_mem (t := Finset.univ) fun l _ => hlow l)
  convert hmem using 1
  simp only [map_sum, map_sub, e, Finset.sum_sub_distrib]
  abel

/-- The fundamental chains induce an isomorphism on homology. -/
theorem isHomologyIso_fundHom : (fundHom hdd).IsHomologyIso := by
  refine (fundHom hdd).isHomologyIso_of_filtration
    (levelFiltration (fun _ z => (vertexState z.1.1).card) fun q z => ?_)
    (levelFiltration cubeLevel cubicalBoundary_level) (fun r q s hs => ?_) (fun r q => ?_)
    fun r q => ?_
  · rw [vertexBoundary, ofValues_single, one_smul]
    refine neg_mem (sum_mem fun i _ => zsmul_mem ?_ _)
    refine mem_levelGroup.2 fun w hw => Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨y, rfl⟩
    have := card_clearBit i.2
    dsimp only at hw
    omega
  · exact map_mem_of_mem_supportedOn (fundMap F k q)
      (fun z hz => by
        rw [fundMap_single, one_smul]
        exact cubesOver_mem _ _ hz _) hs
  · intro (y : CubeIndex F k q →₀ ℤ) hy hdy
    rcases eq_or_ne y 0 with rfl | hne
    · exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    obtain ⟨s, hs, b, hb, hmem⟩ := exists_sub_fundMap_mem (exists_eq_length_add hne) hy
      fun q' e y' he => by
        subst e
        obtain rfl := eq_of_heq he
        exact ofBasis_d q' y ▸ hdy q'
    exact ⟨s, hs, b, hb, by rw [ofBasis_d]; exact hmem⟩
  · intro (s : VertexIndex F k q →₀ ℤ) hs b hb he
    refine mem_levelGroup.2 fun z hz => ?_
    rcases (show r ≤ (vertexState z.1.1).card from hz).eq_or_lt with hzr | hzr
    · rw [ofBasis_d] at he
      have h := cubesPart_eq_zero z.1.2 z.2 hzr.symm he
      rw [map_sub] at h
      erw [fundMap_part] at h
      rw [cubesPart_cubicalBoundary z.1.2 z.2 hzr.symm (by have := z.2; omega) hb, sub_eq_zero] at h
      exact (hasFundamentalClass (CubePlus.vertex z.1.1)).inj _ ⟨_, h.symm⟩
    · exact mem_levelGroup.1 hs z hzr

end Canon.LinkHomology.RealizationCohomology

end
