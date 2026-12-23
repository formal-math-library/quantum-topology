/-
The Thom isomorphism of a quotient by a finite group.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.OpenCochains.Gysin
import Canon.Lemmas.OpenCochains.QuotientTransfer

/-!
# The Thom isomorphism of a quotient by a finite group

Let a finite group `G` act on `Y` and `Z`, with quotients `X` and `W`, and let `q' : Z → Y` be
equivariant, over `q : W → X`.  If the product with a relative cocycle of `(Z, P⁻¹ D)` is an
isomorphism and the class of this cocycle is the pull-back of a class of `(W, D)`, then the product
with the latter is an isomorphism, with coefficients in a field of characteristic zero.

## Main results

* `OpenCochains.HasThomIso.of_quotient`: the Thom isomorphism descends to a quotient for which
  pull-backs are injective and invariant classes of the base are pull-backs.
* `OpenCochains.HasThomIso.of_linear_quotient`: this holds for open parts of normed spaces on which
  the group acts linearly.
-/

open AlgebraicTopology Set StableMappingClass.Moduli

noncomputable section

namespace OpenCochains

variable {F : Type} [CommRing F] {X Y W Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace Z] {k n : ℕ}

/-- A coboundary is a coboundary relative to the empty set. -/
theorem mem_singularCoboundariesB_iff {φ : singularCochain X F n} :
    φ ∈ singularCoboundariesB F X F n ↔ φ ∈ relativeCoboundaries F X F ∅ n := by
  cases n with
  | zero => exact Iff.rfl
  | succ m =>
    refine mem_singularCoboundaries_succ_iff.trans ?_
    exact ⟨fun ⟨ψ, h⟩ => ⟨ψ, mem_relativeCochains_empty ψ, h⟩, fun ⟨ψ, _, h⟩ => ⟨ψ, h⟩⟩

/-- A cochain of degree `n + (k + 1)` is a relative coboundary exactly when it is the coboundary of
a relative cochain of degree `n + k`. -/
theorem mem_relativeCoboundaries_add_iff {S : Set X} {c : singularCochain X F (n + (k + 1))} :
    c ∈ relativeCoboundaries F X F S (n + (k + 1)) ↔
      ∃ e : relativeCochains F X F S (n + k), singularCoboundary F X F (n + k) e.1 = c :=
  ⟨fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩, fun ⟨e, h⟩ => ⟨e.1, e.2, h⟩⟩

/-- The pull-back of a relative coboundary is a relative coboundary. -/
theorem singularCochainMap_mem_relativeCoboundaries {S : Set X} {T : Set Y} {f : C(X, Y)}
    (hf : MapsTo f S T) {c : singularCochain Y F n} (hc : c ∈ relativeCoboundaries F Y F T n) :
    singularCochainMap F F n f c ∈ relativeCoboundaries F X F S n :=
  relativeCoboundaries_le_comap_relativeCocycleMap F F n f hf
    (x := ⟨c, relativeCoboundaries_le_relativeCocycles_of _ _ hc⟩) hc

section Product

variable {D : Set Z} {q : C(Z, Y)} {a b : singularCochain Y F n} {η θ : singularCochain Z F k}

/-- The product of the pull-back of a cocycle with a relative cocycle is a relative cocycle. -/
theorem cup_mem_relativeCocycles (ha : a ∈ singularCocyclesB F Y F n)
    (hη : η ∈ relativeCocycles F Z F D k) :
    cochainCupAux (LinearMap.mul F F) n k (n + k) (singularCochainMap F F n q a) η ∈
      relativeCocycles F Z F D (n + k) :=
  ⟨cochainCupAux_mem_relativeCochains_right _ hη.1 _ _ _,
    cochainCup_mem_singularCocycles _ (singularCocycleMap F F n q ⟨a, ha⟩).2 hη.2⟩

/-- Cocycles with the same class have the same product with a relative cocycle, up to a relative
coboundary. -/
theorem cup_sub_mem_left (h : a - b ∈ singularCoboundariesB F Y F n)
    (hη : η ∈ relativeCocycles F Z F D k) :
    cochainCupAux (LinearMap.mul F F) n k (n + k) (singularCochainMap F F n q a) η -
        cochainCupAux (LinearMap.mul F F) n k (n + k) (singularCochainMap F F n q b) η ∈
      relativeCoboundaries F Z F D (n + k) := by
  rw [← LinearMap.sub_apply, ← map_sub, ← map_sub]
  have h' : singularCochainMap F F n q (a - b) ∈ relativeCoboundaries F Z F ∅ n :=
    singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage q ∅)
      (mem_singularCoboundariesB_iff.1 h)
  obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul F F) h' hη
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, e⟩

/-- Relative cocycles with the same class have the same product with a cocycle, up to a relative
coboundary. -/
theorem cup_sub_mem_right (ha : a ∈ singularCocyclesB F Y F n)
    (h : η - θ ∈ relativeCoboundaries F Z F D k) :
    cochainCupAux (LinearMap.mul F F) n k (n + k) (singularCochainMap F F n q a) η -
        cochainCupAux (LinearMap.mul F F) n k (n + k) (singularCochainMap F F n q a) θ ∈
      relativeCoboundaries F Z F D (n + k) := by
  rw [← map_sub]
  exact cochainCup_mem_relativeCoboundaries_right _ (singularCocycleMap F F n q ⟨a, ha⟩).2 h

end Product

variable {G : Type*} [Group G] [MulAction G Y] [ContinuousConstSMul G Y] [MulAction G Z]
  [ContinuousConstSMul G Z] {p : C(Y, X)} {P : C(Z, W)} {q : C(W, X)} {q' : C(Z, Y)} {D : Set W}
  {η : relativeCocycles F W F D (k + 1)} {η' : relativeCocycles F Z F (P ⁻¹' D) (k + 1)}

/-- **The Thom isomorphism descends to a quotient.** -/
theorem HasThomIso.of_quotient (h : HasThomIso q' η')
    (hη : relativeCohomology.map F F (k + 1) P (mapsTo_preimage P D) (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk η')
    (hqP : q.comp P = p.comp q') (hq' : ∀ (g : G) z, q' (g • z) = g • q' z)
    (hPG : ∀ (g : G) z, P (g • z) = P z)
    (hP : ∀ n, Function.Injective (relativeCohomology.map F F n P (mapsTo_preimage P D)))
    (hp : ∀ n, Function.Injective (relativeCohomology.map F F n p (mapsTo_preimage p ∅)))
    (hinv : ∀ n (c : relativeCohomology F Y F (p ⁻¹' ∅) n),
      (∀ g : G, relativeCohomology.map F F n (translateMap G g)
        (mapsTo_preimage (translateMap G g) ∅) c = c) →
      ∃ b, relativeCohomology.map F F n p (mapsTo_preimage p ∅) b = c) :
    HasThomIso q η := by
  -- a relative cocycle is a relative coboundary when its pull-back is
  have hP' : ∀ {n} {c : singularCochain W F n} (hc : c ∈ relativeCocycles F W F D n),
      singularCochainMap F F n P c ∈ relativeCoboundaries F Z F (P ⁻¹' D) n →
        c ∈ relativeCoboundaries F W F D n := fun {n c} hc h' =>
    (relativeCohomology.mk_eq_zero_iff ⟨c, hc⟩).1 (hP n (by
      rw [map_zero]
      exact (relativeCohomology.mk_eq_zero_iff
        (relativeCocycleMap F F n P (mapsTo_preimage P D) ⟨c, hc⟩)).2 h'))
  have hp' : ∀ {n} {c : singularCochain X F n} (hc : c ∈ singularCocyclesB F X F n),
      singularCochainMap F F n p c ∈ singularCoboundariesB F Y F n →
        c ∈ singularCoboundariesB F X F n := fun {n c} hc h' => by
    refine mem_singularCoboundariesB_iff.2 ((relativeCohomology.mk_eq_zero_iff
      ⟨c, mem_relativeCochains_empty c, hc⟩).1 (hp n ?_))
    rw [map_zero]
    exact (relativeCohomology.mk_eq_zero_iff (relativeCocycleMap F F n p (mapsTo_preimage p ∅)
      ⟨c, mem_relativeCochains_empty c, hc⟩)).2 (mem_singularCoboundariesB_iff.1 h')
  have hη' : singularCochainMap F F (k + 1) P η.1 - η'.1 ∈
      relativeCoboundaries F Z F (P ⁻¹' D) (k + 1) :=
    (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap F F (k + 1) P (mapsTo_preimage P D) η)
      η').1 hη
  -- the pull-back of a product with `η`
  have hcup : ∀ {n} {a : singularCochain X F n} (ha : a ∈ singularCocyclesB F X F n),
      singularCochainMap F F (n + (k + 1)) P (cochainCupAux (LinearMap.mul F F) n (k + 1)
        (n + (k + 1)) (singularCochainMap F F n q a) η.1) -
      cochainCupAux (LinearMap.mul F F) n (k + 1) (n + (k + 1))
        (singularCochainMap F F n q' (singularCochainMap F F n p a)) η'.1 ∈
      relativeCoboundaries F Z F (P ⁻¹' D) (n + (k + 1)) := fun {n a} ha => by
    rw [singularCochainMap_cochainCupAux, ← LinearMap.comp_apply (singularCochainMap F F n P),
      ← singularCochainMap_comp, hqP, singularCochainMap_comp, LinearMap.comp_apply]
    exact cup_sub_mem_right (singularCocycleMap F F n p ⟨a, ha⟩).2 hη'
  refine ⟨fun c hc => ?_, fun n hn c hc => ?_, fun n c hc => ?_, fun n φ b hb => ?_⟩
  · exact hP' ⟨c.2, hc⟩ (h.zero ⟨_, (relativeCocycleMap F F 0 P (mapsTo_preimage P D)
      ⟨c.1, c.2, hc⟩).2.1⟩ (relativeCocycleMap F F 0 P (mapsTo_preimage P D) ⟨c.1, c.2, hc⟩).2.2)
  · obtain ⟨e, he⟩ := h.primitive n hn ⟨_, (relativeCocycleMap F F (n + 1) P (mapsTo_preimage P D)
      ⟨c.1, c.2, hc⟩).2.1⟩ (relativeCocycleMap F F (n + 1) P (mapsTo_preimage P D)
        ⟨c.1, c.2, hc⟩).2.2
    obtain ⟨e', he', h'⟩ := mem_relativeCoboundaries_succ_iff.1 (hP' ⟨c.2, hc⟩
      (mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, he.symm⟩))
    exact ⟨⟨e', he'⟩, h'.symm⟩
  · obtain ⟨a', e', h'⟩ := h.cup_add n ⟨_, (relativeCocycleMap F F (n + (k + 1)) P
      (mapsTo_preimage P D) ⟨c.1, c.2, hc⟩).2.1⟩ (relativeCocycleMap F F (n + (k + 1)) P
        (mapsTo_preimage P D) ⟨c.1, c.2, hc⟩).2.2
    change singularCochainMap F F (n + (k + 1)) P c.1 = _ at h'
    -- the class of `a'` is invariant
    have hPg : ∀ (g : G), P.comp (translateMap G g) = P := fun g => ContinuousMap.ext (hPG g)
    have hD : ∀ (g : G), MapsTo (translateMap G g) (P ⁻¹' D) (P ⁻¹' D) := fun g z hz => by
      rw [mem_preimage]
      exact (hPG g z).symm ▸ hz
    have hg : ∀ g : G, singularCochainMap F F n (translateMap G g) a'.1 - a'.1 ∈
        singularCoboundariesB F Y F n := fun g => by
      have h1 : singularCochainMap F F (k + 1) (translateMap G g) η'.1 - η'.1 ∈
          relativeCoboundaries F Z F (P ⁻¹' D) (k + 1) := by
        have h2 := singularCochainMap_mem_relativeCoboundaries (hD g) hη'
        rw [map_sub, ← LinearMap.comp_apply, ← singularCochainMap_comp, hPg] at h2
        convert sub_mem hη' h2 using 1
        abel
      have h2 := congrArg (singularCochainMap F F (n + (k + 1)) (translateMap G g)) h'
      have hqg : q'.comp (translateMap G g) = (translateMap G g).comp q' :=
        ContinuousMap.ext (hq' g)
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hPg, h', map_add,
        singularCochainMap_cochainCupAux, ← LinearMap.comp_apply (singularCochainMap F F n _),
        ← singularCochainMap_comp, hqg, singularCochainMap_comp, LinearMap.comp_apply] at h2
      have he := mem_relativeCoboundaries_add_iff.2 ⟨e', rfl⟩
      have h3 := sub_mem (sub_mem he (singularCochainMap_mem_relativeCoboundaries (hD g) he))
        (cup_sub_mem_right (q := q') (singularCocycleMap F F n (translateMap G g) a').2 h1)
      obtain ⟨b, hb⟩ := mem_relativeCoboundaries_add_iff.1 h3
      refine h.injective n (singularCocycleMap F F n (translateMap G g) a' - a') b (hb.trans ?_)
      change _ = cochainCupAux (LinearMap.mul F F) n (k + 1) (n + (k + 1)) (singularCochainMap F F n
        q' (singularCochainMap F F n (translateMap G g) a'.1 - a'.1)) η'.1
      rw [map_sub, map_sub, LinearMap.sub_apply, coe_singularCocycleMap]
      linear_combination h2
    obtain ⟨b, hb⟩ := hinv n (Submodule.Quotient.mk ⟨a'.1, mem_relativeCochains_empty _, a'.2⟩)
      fun g => (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap F F n (translateMap G g)
        (mapsTo_preimage (translateMap G g) ∅) ⟨a'.1, mem_relativeCochains_empty _, a'.2⟩) _).2
          (mem_singularCoboundariesB_iff.1 (hg g))
    obtain ⟨⟨a, ha₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have ha : singularCochainMap F F n p a - a'.1 ∈ singularCoboundariesB F Y F n :=
      mem_singularCoboundariesB_iff.2 ((relativeCohomology.mk_eq_mk_iff
        (relativeCocycleMap F F n p (mapsTo_preimage p ∅) ⟨a, ha₀⟩) _).1 hb)
    have h2 : c.1 - cochainCupAux (LinearMap.mul F F) n (k + 1) (n + (k + 1))
        (singularCochainMap F F n q a) η.1 ∈ relativeCoboundaries F W F D (n + (k + 1)) := by
      refine hP' (sub_mem ⟨c.2, hc⟩ (cup_mem_relativeCocycles ha₀.2 η.2)) ?_
      have h3 := sub_mem (sub_mem (mem_relativeCoboundaries_add_iff.2 ⟨e', rfl⟩)
        (hcup ha₀.2)) (cup_sub_mem_left (q := q') (k := k + 1) ha η'.2)
      rw [map_sub, h']
      convert h3 using 1
      abel
    obtain ⟨e, h4⟩ := mem_relativeCoboundaries_add_iff.1 h2
    exact ⟨⟨a, ha₀.2⟩, e, sub_eq_iff_eq_add'.1 h4.symm⟩
  · have h1 := sub_mem (singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage P D)
      (mem_relativeCoboundaries_add_iff.2 ⟨b, hb⟩)) (hcup φ.2)
    rw [sub_sub_cancel] at h1
    obtain ⟨e, h2⟩ := mem_relativeCoboundaries_add_iff.1 h1
    exact hp' φ.2 (h.injective n (singularCocycleMap F F n p φ) e h2)

/-- **The Thom isomorphism descends to the quotient of open parts of normed spaces by a finite
group acting linearly**, with coefficients in a field of characteristic zero. -/
theorem HasThomIso.of_linear_quotient {F : Type} [Field F] [CharZero F] [Fintype G]
    {η : relativeCocycles F W F D (k + 1)} {η' : relativeCocycles F Z F (P ⁻¹' D) (k + 1)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Y → E} {L : G → E →L[ℝ] E}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ι' : Z → E'} {L' : G → E' →L[ℝ] E'}
    (hι : Topology.IsOpenEmbedding ι) (hL : ∀ (g : G) y, ι (g • y) = L g (ι y))
    (hpo : IsOpenMap p) (hps : Function.Surjective p)
    (hpf : ∀ a b, p a = p b ↔ ∃ g : G, g • a = b)
    (hι' : Topology.IsOpenEmbedding ι') (hL' : ∀ (g : G) z, ι' (g • z) = L' g (ι' z))
    (hPo : IsOpenMap P) (hPs : Function.Surjective P)
    (hPf : ∀ a b, P a = P b ↔ ∃ g : G, g • a = b) (hD : IsOpen D)
    (hqP : q.comp P = p.comp q') (hq' : ∀ (g : G) z, q' (g • z) = g • q' z)
    (hη : relativeCohomology.map F F (k + 1) P (mapsTo_preimage P D) (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk η') (h : HasThomIso q' η') : HasThomIso q η :=
  h.of_quotient hη hqP hq' (fun g z => ((hPf z (g • z)).2 ⟨g, rfl⟩).symm)
    (fun _ => map_quotient_injective hι' hL' hPo hPs hPf hD)
    (fun _ => map_quotient_injective hι hL hpo hps hpf isOpen_empty)
    fun _ _ hc => exists_map_quotient_eq hι hL hpo hps hpf isOpen_empty _ hc

end OpenCochains
