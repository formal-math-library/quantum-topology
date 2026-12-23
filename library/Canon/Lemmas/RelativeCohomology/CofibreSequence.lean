/-
The exact cohomology sequence of a cofibre sequence.
-/
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.Topology.Collapse

/-!
# The cohomology of a cofibre sequence

Let `S` be a cofibred subset of a space `X` and `c : X → Q` a collapse of `S`, so that `Q` is the
space `X / S`.  Then `c` induces a bijection from the cohomology of `Q` relative to the point
`c(S)` to the cohomology of `X` relative to `S`.

For an embedding `i : A → X` with cofibred range, a collapse `c : X → Q` of the range of `i` and
a point `a₀` of `A`, this gives a connecting homomorphism
`H^n(A, a₀) → H^(n + 1)(Q, c (i a₀))` and the exact sequence

`H^n(Q, c (i a₀)) → H^n(X, i a₀) → H^n(A, a₀) → H^(n + 1)(Q, c (i a₀)) → H^(n + 1)(X, i a₀)`

of `c^*`, `i^*`, the connecting homomorphism and `c^*`, in which the first homomorphism is
injective for `n = 0`.  The connecting homomorphism is natural for maps of such sequences.

## Main definitions

* `AlgebraicTopology.relativeCohomology.cofibreConnecting`: the connecting homomorphism
  `H^n(A, a₀) → H^(n + 1)(Q, c (i a₀))`.

## Main results

* `AlgebraicTopology.relativeCohomology.bijective_map_of_isCollapse`: the cohomology of `X / S`
  relative to its base point is the cohomology of `X` relative to `S`.
* `AlgebraicTopology.relativeCohomology.exact_map_collapse_map_embedding`,
  `exact_map_embedding_cofibreConnecting`, `exact_cofibreConnecting_map_collapse`: the exact
  sequence.
* `AlgebraicTopology.relativeCohomology.injective_map_collapse_zero`: `c^*` is injective in
  degree `0`.
* `AlgebraicTopology.relativeCohomology.cofibreConnecting_map`: naturality of the connecting
  homomorphism.
-/

universe u v w

open unitInterval Topology

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (G : Type v) [AddCommGroup G] [Module R G]
  {X Q : Type u} [TopologicalSpace X] [TopologicalSpace Q]

/-- In degree `0` the homomorphism `H^0(X, S) → H^0(X, T)` induced by the identity, for subsets
`T ⊆ S`, is injective: a relative cocycle of degree `0` whose class vanishes is zero. -/
theorem relativeCohomology.map_id_zero_injective {S T : Set X}
    (hid : Set.MapsTo (ContinuousMap.id X) T S) :
    Function.Injective (relativeCohomology.map R G 0 (ContinuousMap.id X) hid) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hz
  have h0 : singularCochainMap R G 0 (ContinuousMap.id X) (φ : singularCochain X G 0) = 0 :=
    mem_relativeCoboundaries_zero_iff.1 hz
  rw [singularCochainMap_id, LinearMap.id_apply] at h0
  rw [relativeCohomology.mk_eq_zero_iff, h0]
  exact Submodule.zero_mem _

/-- A collapse of `S` maps `S` to the image of any of its points. -/
theorem mapsTo_singleton_of_isCollapse {S : Set X} {c : X → Q} (hc : IsCollapse S c) {x₀ : X}
    (hx₀ : x₀ ∈ S) : Set.MapsTo c S {c x₀} :=
  fun _ hx => hc.eq_of_mem hx hx₀

/-- **The cohomology of a quotient by a cofibred subset.**  Let `S` be a cofibred subset of `X`,
let `c : X → Q` be a collapse of `S` and `x₀` a point of `S`.  Then `c` induces a bijection
`H^n(Q, c x₀; G) → H^n(X, S; G)`. -/
theorem relativeCohomology.bijective_map_of_isCollapse {S : Set X} (hS : Cofibred S)
    (c : C(X, Q)) (hc : IsCollapse S c) {x₀ : X} (hx₀ : x₀ ∈ S) (n : ℕ)
    (hm : Set.MapsTo c S {c x₀}) :
    Function.Bijective (relativeCohomology.map R G n c hm) := by
  have hScl : IsClosed S := hS.isClosed
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hS
  -- the neighbourhood `V` of `S` and its image `W`, a neighbourhood of the base point of `Q`
  obtain ⟨V, hV⟩ : ∃ V : Set X, V = {x | u x < 1} := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hV]
    exact isOpen_lt u.continuous continuous_const
  have hSV : S ⊆ V := fun x hx => by
    rw [hV]
    change u x < 1
    rw [(hu x).2 hx]
    exact zero_lt_one
  have hVmem : ∀ x ∈ V, h (x, 1) ∈ S := fun x hx => by
    rw [hV] at hx
    exact hmem x 1 hx
  obtain ⟨W, hW⟩ : ∃ W : Set Q, W = c '' V := ⟨_, rfl⟩
  have hcVW : Set.MapsTo c V W := fun x hx => by
    rw [hW]
    exact ⟨x, hx, rfl⟩
  have hpre : c ⁻¹' W = V := by
    ext x
    constructor
    · intro hx
      rw [hW] at hx
      obtain ⟨v, hv, hvx⟩ := hx
      rcases (hc.2 v x).1 hvx with rfl | ⟨-, hx⟩
      · exact hv
      · exact hSV hx
    · exact fun hx => hcVW hx
  have hWo : IsOpen W := hc.1.isOpen_preimage.1 (by rw [hpre]; exact hVo)
  have hpt : c ⁻¹' {c x₀} = S := by
    ext x
    exact ⟨fun hx => hc.mem_of_eq hx₀ hx, fun hx => hc.eq_of_mem hx hx₀⟩
  have hCcl : IsClosed ({c x₀} : Set Q) := hc.1.isClosed_preimage.1 (by rw [hpt]; exact hScl)
  have hx₀W : c x₀ ∈ W := hcVW (hSV hx₀)
  have hCW : ({c x₀} : Set Q) ⊆ interior W := by
    rw [hWo.interior_eq]
    rintro _ rfl
    exact hx₀W
  have hhom : IsHomeomorph (({c x₀} : Set Q)ᶜ.restrictPreimage c) := by
    rw [isHomeomorph_iff_isQuotientMap_injective]
    refine ⟨hc.1.restrictPreimage_isOpen hCcl.isOpen_compl, ?_⟩
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ hxx
    have h1 : c x = c x' := congrArg Subtype.val hxx
    rcases (hc.2 x x').1 h1 with h2 | ⟨h2, -⟩
    · exact Subtype.ext h2
    · exact absurd (hc.eq_of_mem h2 hx₀) hx
  have b₁ := relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage_of_eq R G c hCcl
    hCW hhom n hpre hcVW
  -- the deformation of `X` into `S` near `S`
  let H : C(I × X, X) := ⟨fun p => h (p.2, p.1), by fun_prop⟩
  let k : C(X, X) := ⟨fun x => h (x, 1), by fun_prop⟩
  have hkVS : Set.MapsTo k V S := hVmem
  have hkSS : Set.MapsTo k S S := fun x hx => by
    change h (x, 1) ∈ S
    rw [hfix x hx 1]
    exact hx
  have hidSV : Set.MapsTo (ContinuousMap.id X) S V := hSV
  have hidSS : Set.MapsTo (ContinuousMap.id X) S S := fun _ hx => hx
  have e₁ : relativeCohomology.map R G n (ContinuousMap.id X) hidSS =
      relativeCohomology.map R G n k hkSS :=
    relativeCohomology.map_eq_of_homotopy R G n hidSS hkSS H (fun x => h0 x) (fun x => rfl)
      (fun t x hx => by
        change h (x, t) ∈ S
        rw [hfix x hx t]
        exact hx)
  -- the deformation of `Q` that it induces
  obtain ⟨K, hK⟩ := hc.exists_lift_prod
    (⟨fun p : I × X => c (h (p.2, p.1)), by fun_prop⟩ : C(I × X, Q)) (fun t a ha a' ha' => by
      change c (h (a, t)) = c (h (a', t))
      rw [hfix a ha t, hfix a' ha' t]
      exact hc.eq_of_mem ha ha')
  have hK' : ∀ t x, K (t, c x) = c (h (x, t)) := hK
  let k' : C(Q, Q) := ⟨fun y => K (1, y), by fun_prop⟩
  have hk'W : Set.MapsTo k' W {c x₀} := by
    intro y hy
    rw [hW] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    change K (1, c v) = c x₀
    rw [hK']
    exact hc.eq_of_mem (hVmem v hv) hx₀
  have hk'pt : Set.MapsTo k' {c x₀} {c x₀} := by
    rintro _ rfl
    change K (1, c x₀) = c x₀
    rw [hK', hfix x₀ hx₀ 1]
  have hidQ : Set.MapsTo (ContinuousMap.id Q) {c x₀} W := by
    rintro _ rfl
    exact hx₀W
  have hidQpt : Set.MapsTo (ContinuousMap.id Q) {c x₀} {c x₀} := fun _ hx => hx
  have e₂ : relativeCohomology.map R G n (ContinuousMap.id Q) hidQpt =
      relativeCohomology.map R G n k' hk'pt :=
    relativeCohomology.map_eq_of_homotopy R G n hidQpt hk'pt K (fun y => by
        obtain ⟨x, rfl⟩ := hc.1.surjective y
        rw [hK', h0]
        rfl) (fun y => rfl) (fun t y hy => by
        rw [Set.mem_singleton_iff] at hy ⊢
        rw [hy, hK', hfix x₀ hx₀ t])
  -- the two squares
  have hkc : Set.MapsTo (k'.comp c) V {c x₀} := hk'W.comp hcVW
  have hck : Set.MapsTo (c.comp k) V {c x₀} := hm.comp hkVS
  have hsq : k'.comp c = c.comp k := ContinuousMap.ext fun x => hK' 1 x
  have hcid : Set.MapsTo (c.comp (ContinuousMap.id X)) S W := hcVW.comp hidSV
  have hidc : Set.MapsTo ((ContinuousMap.id Q).comp c) S W := hidQ.comp hm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : relativeCohomology.map R G n (ContinuousMap.id Q) hidQ
        (relativeCohomology.map R G n k' hk'W z) = z := by
      rw [relativeCohomology.map_map R G n k' (ContinuousMap.id Q) hk'W hidQ z hk'pt]
      change relativeCohomology.map R G n k' hk'pt z = z
      rw [← e₂, relativeCohomology.map_id, LinearMap.id_apply]
    have h2 : relativeCohomology.map R G n c hcVW (relativeCohomology.map R G n k' hk'W z) =
        0 := by
      rw [relativeCohomology.map_map R G n k' c hk'W hcVW z hkc,
        relativeCohomology.map_congr R G n hkc hck hsq,
        ← relativeCohomology.map_map R G n c k hm hkVS z hck, hz, map_zero]
    rw [← h1, b₁.1 (h2.trans (map_zero _).symm), map_zero]
  · intro z
    obtain ⟨w, hw⟩ := b₁.2 (relativeCohomology.map R G n k hkVS z)
    refine ⟨relativeCohomology.map R G n (ContinuousMap.id Q) hidQ w, ?_⟩
    rw [relativeCohomology.map_map R G n (ContinuousMap.id Q) c hidQ hm w hidc,
      relativeCohomology.map_congr R G n hidc hcid (show (ContinuousMap.id Q).comp c =
        c.comp (ContinuousMap.id X) from rfl),
      ← relativeCohomology.map_map R G n c (ContinuousMap.id X) hcVW hidSV w hcid, hw,
      relativeCohomology.map_map R G n k (ContinuousMap.id X) hkVS hidSV z hkSS]
    change relativeCohomology.map R G n k hkSS z = z
    rw [← e₁, relativeCohomology.map_id, LinearMap.id_apply]

/-! ### The sequence of an embedding with cofibred range -/

section Embedding

variable {A : Type u} [TopologicalSpace A]

/-- A continuous map, as a continuous map onto its range. -/
def toRange (i : C(A, X)) : C(A, ↥(Set.range i)) :=
  ⟨fun a => ⟨i a, Set.mem_range_self a⟩, i.continuous.subtype_mk _⟩

/-- The inverse of an embedding, as a continuous map from its range. -/
noncomputable def rangeInverse (i : C(A, X)) (hi : IsEmbedding i) : C(↥(Set.range i), A) :=
  ⟨hi.toHomeomorph.symm, hi.toHomeomorph.symm.continuous⟩

/-- The inverse of an embedding sends the image of a point back to the point. -/
theorem rangeInverse_toRange (i : C(A, X)) (hi : IsEmbedding i) (a : A) :
    rangeInverse i hi (toRange i a) = a :=
  hi.toHomeomorph_symm_apply a

/-- An embedding sends the image of a point of its range under the inverse back to the
point. -/
theorem toRange_rangeInverse (i : C(A, X)) (hi : IsEmbedding i) (s : ↥(Set.range i)) :
    toRange i (rangeInverse i hi s) = s := by
  obtain ⟨_, a, rfl⟩ := s
  exact congrArg (toRange i) (rangeInverse_toRange i hi a)

/-- The inverse of an embedding after the embedding is the identity. -/
theorem rangeInverse_comp_toRange (i : C(A, X)) (hi : IsEmbedding i) :
    (rangeInverse i hi).comp (toRange i) = ContinuousMap.id A :=
  ContinuousMap.ext (rangeInverse_toRange i hi)

/-- An embedding after its inverse is the identity of its range. -/
theorem toRange_comp_rangeInverse (i : C(A, X)) (hi : IsEmbedding i) :
    (toRange i).comp (rangeInverse i hi) = ContinuousMap.id ↥(Set.range i) :=
  ContinuousMap.ext (toRange_rangeInverse i hi)

/-- A map onto its range sends a point `a₀` to the point of the range over `i a₀`. -/
theorem toRange_mapsTo (i : C(A, X)) (a₀ : A) :
    Set.MapsTo (toRange i) {a₀} (Subtype.val ⁻¹' {i a₀}) := by
  rintro _ rfl
  rfl

/-- The inverse of an embedding sends the point of the range over `i a₀` to `a₀`. -/
theorem rangeInverse_mapsTo (i : C(A, X)) (hi : IsEmbedding i) (a₀ : A) :
    Set.MapsTo (rangeInverse i hi) (Subtype.val ⁻¹' {i a₀}) {a₀} := by
  intro s hs
  have h1 : s = toRange i a₀ := Subtype.ext hs
  rw [h1, rangeInverse_toRange]
  rfl

/-- The inclusion of the range of a map sends the point over `i a₀` to `i a₀`. -/
theorem restrict_range_mapsTo (i : C(A, X)) (a₀ : A) :
    Set.MapsTo ((ContinuousMap.id X).restrict (Set.range i)) (Subtype.val ⁻¹' {i a₀}) {i a₀} :=
  fun _ hs => hs

/-- The identity of `X` sends the point `i a₀` into the range of `i`. -/
theorem id_mapsTo_range (i : C(A, X)) (a₀ : A) :
    Set.MapsTo (ContinuousMap.id X) {i a₀} (Set.range i) := by
  rintro _ rfl
  exact Set.mem_range_self a₀

/-- Pulling back along the inverse of an embedding is a bijection from the cohomology of the
source to the cohomology of the range. -/
theorem relativeCohomology.bijective_map_rangeInverse (i : C(A, X)) (hi : IsEmbedding i) (a₀ : A)
    (n : ℕ) : Function.Bijective
      (relativeCohomology.map R G n (rangeInverse i hi) (rangeInverse_mapsTo i hi a₀)) :=
  relativeCohomology.bijective_map_of_inverse R G n (rangeInverse i hi) (toRange i)
    (rangeInverse_mapsTo i hi a₀) (toRange_mapsTo i a₀) (toRange_comp_rangeInverse i hi)
    (rangeInverse_comp_toRange i hi)

/-- Pulling a class of `(X, i a₀)` back along `i` and then along the inverse of `i` restricts
it to the range of `i`. -/
theorem relativeCohomology.map_rangeInverse_map (i : C(A, X)) (hi : IsEmbedding i) (a₀ : A)
    (n : ℕ) (him : Set.MapsTo i {a₀} {i a₀}) (d : relativeCohomology R X G {i a₀} n) :
    relativeCohomology.map R G n (rangeInverse i hi) (rangeInverse_mapsTo i hi a₀)
        (relativeCohomology.map R G n i him d) =
      relativeCohomology.map R G n ((ContinuousMap.id X).restrict (Set.range i))
        (restrict_range_mapsTo i a₀) d := by
  have hcomp : Set.MapsTo (i.comp (rangeInverse i hi)) (Subtype.val ⁻¹' {i a₀}) {i a₀} :=
    him.comp (rangeInverse_mapsTo i hi a₀)
  rw [relativeCohomology.map_map R G n i (rangeInverse i hi) him (rangeInverse_mapsTo i hi a₀) d
    hcomp]
  refine congrArg (fun f => f d) (relativeCohomology.map_congr R G n hcomp
    (restrict_range_mapsTo i a₀) (ContinuousMap.ext fun s => ?_))
  exact congrArg Subtype.val (toRange_rangeInverse i hi s)

/-- **The connecting homomorphism of a cofibre sequence.**  Let `i : A → X` be an embedding
whose range is cofibred, `c : X → Q` a collapse of the range of `i`, and `a₀` a point of `A`.
The connecting homomorphism `H^n(A, a₀; G) → H^(n + 1)(Q, c (i a₀); G)` sends a class of `A`,
seen as a class of the range of `i`, to its image under the connecting homomorphism
`H^n(i(A), i a₀) → H^(n + 1)(X, i(A))` of the triple, seen as a class of `Q` through the
bijection `H^(n + 1)(Q, c (i a₀)) → H^(n + 1)(X, i(A))` induced by `c`. -/
noncomputable def relativeCohomology.cofibreConnecting (i : C(A, X)) (c : C(X, Q))
    (hi : IsEmbedding i) (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c) (a₀ : A)
    (n : ℕ) : relativeCohomology R A G {a₀} n →ₗ[R] relativeCohomology R Q G {c (i a₀)} (n + 1) :=
  ((LinearEquiv.ofBijective _ (relativeCohomology.bijective_map_of_isCollapse R G hS c hc
    (Set.mem_range_self a₀) (n + 1)
    (mapsTo_singleton_of_isCollapse hc (Set.mem_range_self a₀)))).symm :
      relativeCohomology R X G (Set.range i) (n + 1) →ₗ[R] _).comp
    ((relativeCohomology.connecting R G (Set.range i) (Subtype.val ⁻¹' {i a₀}) n).comp
      (relativeCohomology.map R G n (rangeInverse i hi) (rangeInverse_mapsTo i hi a₀)))

/-- The pull-back along the collapse of the image of a class under the connecting homomorphism
of a cofibre sequence is the image of the class under the connecting homomorphism of the
triple. -/
theorem relativeCohomology.map_cofibreConnecting (i : C(A, X)) (c : C(X, Q))
    (hi : IsEmbedding i) (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c) (a₀ : A)
    (n : ℕ) (hm : Set.MapsTo c (Set.range i) {c (i a₀)}) (e : relativeCohomology R A G {a₀} n) :
    relativeCohomology.map R G (n + 1) c hm
        (relativeCohomology.cofibreConnecting R G i c hi hS hc a₀ n e) =
      relativeCohomology.connecting R G (Set.range i) (Subtype.val ⁻¹' {i a₀}) n
        (relativeCohomology.map R G n (rangeInverse i hi) (rangeInverse_mapsTo i hi a₀) e) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (relativeCohomology.bijective_map_of_isCollapse R G hS c hc (Set.mem_range_self a₀) (n + 1)
      hm)) _

/-- The homomorphism `H^n(Q, c (i a₀)) → H^n(X, i a₀)` induced by the collapse is the
homomorphism into the cohomology of `X` relative to the range of `i`, followed by the
homomorphism induced by the identity of `X`. -/
theorem relativeCohomology.map_id_map_collapse (i : C(A, X)) (c : C(X, Q)) (a₀ : A) (n : ℕ)
    (hm : Set.MapsTo c (Set.range i) {c (i a₀)}) (hcm : Set.MapsTo c {i a₀} {c (i a₀)})
    (z : relativeCohomology R Q G {c (i a₀)} n) :
    relativeCohomology.map R G n (ContinuousMap.id X) (id_mapsTo_range i a₀)
        (relativeCohomology.map R G n c hm z) =
      relativeCohomology.map R G n c hcm z :=
  relativeCohomology.map_map R G n c (ContinuousMap.id X) hm (id_mapsTo_range i a₀) z hcm

/-- **Exactness at `H^n(X, i a₀)`.**  A class of `(X, i a₀)` restricts to zero on `A` exactly
when it is pulled back from `(Q, c (i a₀))` along the collapse. -/
theorem relativeCohomology.exact_map_collapse_map_embedding (i : C(A, X)) (c : C(X, Q))
    (hi : IsEmbedding i) (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c) (a₀ : A)
    (n : ℕ) (hcm : Set.MapsTo c {i a₀} {c (i a₀)}) (him : Set.MapsTo i {a₀} {i a₀}) :
    Function.Exact (relativeCohomology.map R G n c hcm) (relativeCohomology.map R G n i him) := by
  have hm : Set.MapsTo c (Set.range i) {c (i a₀)} :=
    mapsTo_singleton_of_isCollapse hc (Set.mem_range_self a₀)
  intro d
  constructor
  · intro hd
    have h1 : relativeCohomology.map R G n ((ContinuousMap.id X).restrict (Set.range i))
        (restrict_range_mapsTo i a₀) d = 0 := by
      rw [← relativeCohomology.map_rangeInverse_map R G i hi a₀ n him d, hd, map_zero]
    obtain ⟨d', hd'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R G n
      (id_mapsTo_range i a₀) (restrict_range_mapsTo i a₀) d h1
    obtain ⟨z, hz⟩ := (relativeCohomology.bijective_map_of_isCollapse R G hS c hc
      (Set.mem_range_self a₀) n hm).2 d'
    exact ⟨z, by rw [← relativeCohomology.map_id_map_collapse R G i c a₀ n hm hcm z, hz, hd']⟩
  · rintro ⟨z, rfl⟩
    refine (relativeCohomology.bijective_map_rangeInverse R G i hi a₀ n).1 ?_
    rw [map_zero, relativeCohomology.map_rangeInverse_map R G i hi a₀ n him,
      ← relativeCohomology.map_id_map_collapse R G i c a₀ n hm hcm z]
    exact relativeCohomology.map_restrict_map_id R G n (id_mapsTo_range i a₀)
      (restrict_range_mapsTo i a₀) _

/-- **Exactness at `H^n(A, a₀)`.**  The connecting homomorphism of a cofibre sequence sends a
class of `(A, a₀)` to zero exactly when the class is the restriction of a class of
`(X, i a₀)`. -/
theorem relativeCohomology.exact_map_embedding_cofibreConnecting (i : C(A, X)) (c : C(X, Q))
    (hi : IsEmbedding i) (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c) (a₀ : A)
    (n : ℕ) (him : Set.MapsTo i {a₀} {i a₀}) :
    Function.Exact (relativeCohomology.map R G n i him)
      (relativeCohomology.cofibreConnecting R G i c hi hS hc a₀ n) := by
  have hm : Set.MapsTo c (Set.range i) {c (i a₀)} :=
    mapsTo_singleton_of_isCollapse hc (Set.mem_range_self a₀)
  have hb := relativeCohomology.bijective_map_of_isCollapse R G hS c hc (Set.mem_range_self a₀)
    (n + 1) hm
  have hsub : ({i a₀} : Set X) ⊆ Set.range i := by
    rintro _ rfl
    exact Set.mem_range_self a₀
  intro e
  constructor
  · intro he
    have h1 : relativeCohomology.connecting R G (Set.range i) (Subtype.val ⁻¹' {i a₀}) n
        (relativeCohomology.map R G n (rangeInverse i hi) (rangeInverse_mapsTo i hi a₀) e) =
        0 := by
      rw [← relativeCohomology.map_cofibreConnecting R G i c hi hS hc a₀ n hm e, he, map_zero]
    obtain ⟨d, hd⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R G n hsub
      (restrict_range_mapsTo i a₀) _ h1
    refine ⟨d, (relativeCohomology.bijective_map_rangeInverse R G i hi a₀ n).1 ?_⟩
    rw [relativeCohomology.map_rangeInverse_map R G i hi a₀ n him, hd]
  · rintro ⟨d, rfl⟩
    refine hb.1 ?_
    rw [map_zero, relativeCohomology.map_cofibreConnecting R G i c hi hS hc a₀ n hm,
      relativeCohomology.map_rangeInverse_map R G i hi a₀ n him]
    exact relativeCohomology.connecting_map_restrict R G n (restrict_range_mapsTo i a₀) d

/-- **Exactness at `H^(n + 1)(Q, c (i a₀))`.**  A class of `(Q, c (i a₀))` of degree `n + 1` is
pulled back to zero along the collapse exactly when it is in the image of the connecting
homomorphism of the cofibre sequence. -/
theorem relativeCohomology.exact_cofibreConnecting_map_collapse (i : C(A, X)) (c : C(X, Q))
    (hi : IsEmbedding i) (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c) (a₀ : A)
    (n : ℕ) (hcm : Set.MapsTo c {i a₀} {c (i a₀)}) :
    Function.Exact (relativeCohomology.cofibreConnecting R G i c hi hS hc a₀ n)
      (relativeCohomology.map R G (n + 1) c hcm) := by
  have hm : Set.MapsTo c (Set.range i) {c (i a₀)} :=
    mapsTo_singleton_of_isCollapse hc (Set.mem_range_self a₀)
  have hb := relativeCohomology.bijective_map_of_isCollapse R G hS c hc (Set.mem_range_self a₀)
    (n + 1) hm
  intro z
  constructor
  · intro hz
    rw [← relativeCohomology.map_id_map_collapse R G i c a₀ (n + 1) hm hcm z] at hz
    obtain ⟨e', he'⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R G n
      (id_mapsTo_range i a₀) _ hz
    obtain ⟨e, rfl⟩ := (relativeCohomology.bijective_map_rangeInverse R G i hi a₀ n).2 e'
    refine ⟨e, hb.1 ?_⟩
    rw [relativeCohomology.map_cofibreConnecting R G i c hi hS hc a₀ n hm, he']
  · rintro ⟨e, rfl⟩
    rw [← relativeCohomology.map_id_map_collapse R G i c a₀ (n + 1) hm hcm,
      relativeCohomology.map_cofibreConnecting R G i c hi hS hc a₀ n hm]
    exact relativeCohomology.map_id_connecting R G n (id_mapsTo_range i a₀) _

/-- In degree `0` the collapse of a cofibre sequence induces an injective homomorphism
`H^0(Q, c (i a₀)) → H^0(X, i a₀)`. -/
theorem relativeCohomology.injective_map_collapse_zero (i : C(A, X)) (c : C(X, Q))
    (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c) (a₀ : A)
    (hcm : Set.MapsTo c {i a₀} {c (i a₀)}) :
    Function.Injective (relativeCohomology.map R G 0 c hcm) := by
  have hm : Set.MapsTo c (Set.range i) {c (i a₀)} :=
    mapsTo_singleton_of_isCollapse hc (Set.mem_range_self a₀)
  have hb := relativeCohomology.bijective_map_of_isCollapse R G hS c hc (Set.mem_range_self a₀)
    0 hm
  intro z z' hzz
  rw [← relativeCohomology.map_id_map_collapse R G i c a₀ 0 hm hcm z,
    ← relativeCohomology.map_id_map_collapse R G i c a₀ 0 hm hcm z'] at hzz
  exact hb.1 (relativeCohomology.map_id_zero_injective R G (id_mapsTo_range i a₀) hzz)

/-- **Naturality of the connecting homomorphism of a cofibre sequence.**  Let `i : A → X`,
`c : X → Q` and `i' : A' → X'`, `c' : X' → Q'` be two cofibre sequences, and let `fA : A → A'`,
`fX : X → X'` and `fQ : Q → Q'` be maps with `fX ∘ i = i' ∘ fA` and `fQ ∘ c = c' ∘ fX`, where
`fA` sends the base point `a₀` of `A` to the base point `a₀'` of `A'`.  Then pulling a class of
`(A', a₀')` back along `fA` and applying the connecting homomorphism of the first sequence is
the same as applying the connecting homomorphism of the second sequence and pulling back along
`fQ`. -/
theorem relativeCohomology.cofibreConnecting_map {A' X' Q' : Type u} [TopologicalSpace A']
    [TopologicalSpace X'] [TopologicalSpace Q'] (i : C(A, X)) (c : C(X, Q))
    (hi : IsEmbedding i) (hS : Cofibred (Set.range i)) (hc : IsCollapse (Set.range i) c)
    (i' : C(A', X')) (c' : C(X', Q')) (hi' : IsEmbedding i') (hS' : Cofibred (Set.range i'))
    (hc' : IsCollapse (Set.range i') c') (fA : C(A, A')) (fX : C(X, X')) (fQ : C(Q, Q'))
    (hfi : ∀ a, fX (i a) = i' (fA a)) (hfc : ∀ x, fQ (c x) = c' (fX x)) {a₀ : A} {a₀' : A'}
    (n : ℕ) (hA : Set.MapsTo fA {a₀} {a₀'}) (hQ : Set.MapsTo fQ {c (i a₀)} {c' (i' a₀')})
    (e : relativeCohomology R A' G {a₀'} n) :
    relativeCohomology.cofibreConnecting R G i c hi hS hc a₀ n
        (relativeCohomology.map R G n fA hA e) =
      relativeCohomology.map R G (n + 1) fQ hQ
        (relativeCohomology.cofibreConnecting R G i' c' hi' hS' hc' a₀' n e) := by
  have ha₀ : fA a₀ = a₀' := hA rfl
  have hm : Set.MapsTo c (Set.range i) {c (i a₀)} :=
    mapsTo_singleton_of_isCollapse hc (Set.mem_range_self a₀)
  have hm' : Set.MapsTo c' (Set.range i') {c' (i' a₀')} :=
    mapsTo_singleton_of_isCollapse hc' (Set.mem_range_self a₀')
  have hb := relativeCohomology.bijective_map_of_isCollapse R G hS c hc (Set.mem_range_self a₀)
    (n + 1) hm
  -- the map induced by `fX` on the ranges
  have hfS : Set.MapsTo fX (Set.range i) (Set.range i') := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fA a, (hfi a).symm⟩
  let f' : C(↥(Set.range i), ↥(Set.range i')) := ⟨hfS.restrict fX _ _, fX.continuous.restrict hfS⟩
  have hf' : ∀ s, (f' s : X') = fX s := fun _ => rfl
  have hf'T : Set.MapsTo f' (Subtype.val ⁻¹' {i a₀}) (Subtype.val ⁻¹' {i' a₀'}) := by
    intro s hs
    change fX s = i' a₀'
    rw [show (s : X) = i a₀ from hs, hfi, ha₀]
  refine hb.1 ?_
  have hQc : Set.MapsTo (fQ.comp c) (Set.range i) {c' (i' a₀')} := hQ.comp hm
  have hcX : Set.MapsTo (c'.comp fX) (Set.range i) {c' (i' a₀')} := hm'.comp hfS
  have hrf : Set.MapsTo ((rangeInverse i' hi').comp f') (Subtype.val ⁻¹' {i a₀}) {a₀'} :=
    (rangeInverse_mapsTo i' hi' a₀').comp hf'T
  have hfr : Set.MapsTo (fA.comp (rangeInverse i hi)) (Subtype.val ⁻¹' {i a₀}) {a₀'} :=
    hA.comp (rangeInverse_mapsTo i hi a₀)
  have hcomm : (rangeInverse i' hi').comp f' = fA.comp (rangeInverse i hi) := by
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨_, a, rfl⟩ := s
    have h1 : f' (toRange i a) = toRange i' (fA a) := Subtype.ext (hfi a)
    change rangeInverse i' hi' (f' (toRange i a)) = fA (rangeInverse i hi (toRange i a))
    rw [h1, rangeInverse_toRange, rangeInverse_toRange]
  rw [relativeCohomology.map_cofibreConnecting R G i c hi hS hc a₀ n hm,
    relativeCohomology.map_map R G (n + 1) fQ c hQ hm _ hQc,
    relativeCohomology.map_congr R G (n + 1) hQc hcX (ContinuousMap.ext hfc),
    ← relativeCohomology.map_map R G (n + 1) c' fX hm' hfS _ hcX,
    relativeCohomology.map_cofibreConnecting R G i' c' hi' hS' hc' a₀' n hm',
    relativeCohomology.map_connecting R G fX hfS f' hf' hf'T,
    relativeCohomology.map_map R G n (rangeInverse i' hi') f' (rangeInverse_mapsTo i' hi' a₀')
      hf'T e hrf,
    relativeCohomology.map_map R G n fA (rangeInverse i hi) hA (rangeInverse_mapsTo i hi a₀) e
      hfr,
    relativeCohomology.map_congr R G n hrf hfr hcomm]

end Embedding

end AlgebraicTopology
