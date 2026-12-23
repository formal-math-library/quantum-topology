/-
The base of the tower and the branch in which the product of the strands is no proper power.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Induction
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.StrandQuotient
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Transfer
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.PushoutI

/-!
# The base of the tower

The tower stands on the amalgam of the quotient of `A₀ * ⟨t⟩` by a power of the product of the
strands with the group `A` of the capped second side, along the part `A₀` of `A` in which the
strands run.  Sections and the gauge pass to this amalgam.  If the product of the strands is no
proper power, this gives a group in which the slope dies and into which the first side injects.

## Main results

* `Manifold3.CyclicSurgery.Tower.HasSections.comp_injective`
* `Manifold3.CyclicSurgery.Tower.exists_base`
* `Manifold3.CyclicSurgery.Tower.exists_injective_primitive`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Monoid TreeSpelling TreeSpelling.CoprodInt Finset

universe u

/-- Strand products of equal strands are equal. -/
theorem strandWord_congr {W : Type*} [Group W] {a a' b b' : ℕ → W} :
    ∀ {n : ℕ}, (∀ j < n, a j = a' j) → (∀ j < n, b j = b' j) →
      strandWord a b n = strandWord a' b' n
  | 0, _, _ => rfl
  | n + 1, ha, hb => by
    show _ * _ * _ = _ * _ * _
    rw [ha n n.lt_succ_self, hb n n.lt_succ_self,
      strandWord_congr (fun j hj => ha j (hj.trans n.lt_succ_self))
        fun j hj => hb j (hj.trans n.lt_succ_self)]

/-- **Sections pass to a larger group.** -/
theorem HasSections.comp_injective {G P P' : Type u} [Group G] [Group P] [Group P'] {J : Type*}
    {p : G →* P} {e : J → G} (h : HasSections p e) {ι : P →* P'} (hι : Function.Injective ι) :
    HasSections (ι.comp p) e := by
  intro E V _ _ π κ hπ hκ hker hconj r hr
  obtain ⟨coord, hcoord⟩ := exists_cosetCoord hι
  let R := Quotient (QuotientGroup.rightRel ι.range)
  let eqv : (P → R → V) ≃+ (P' → V) :=
    { toFun := fun f x => f (coord x).1 (coord x).2
      invFun := fun f g c => f (coord.symm (g, c))
      left_inv := fun f => by funext g c; simp
      right_inv := fun f => by funext x; simp
      map_add' := fun f f' => rfl }
  refine h E (R → V) π (κ.comp eqv.toAddMonoidHom.toMultiplicative) hπ
    (hκ.comp fun f f' hf => Multiplicative.toAdd.injective
      (eqv.injective (congrArg Multiplicative.toAdd hf)))
    ?_ (fun x f => ?_) r hr
  · rw [hker]
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨.ofAdd (eqv.symm f.toAdd), congrArg κ (congrArg Multiplicative.ofAdd
        (eqv.apply_symm_apply f.toAdd))⟩
    · rintro ⟨f, rfl⟩
      exact ⟨_, rfl⟩
  · show x * κ (.ofAdd (eqv f)) * x⁻¹ = κ (.ofAdd (eqv _))
    rw [hconj]
    congr 2
    funext t
    show f (coord _).1 (coord _).2 = f ((p (π x))⁻¹ * (coord t).1) (coord t).2
    rw [MonoidHom.comp_apply, hcoord]

/-- **The amalgam.** A group receives `A` and a group containing the subgroup `A₀` of `A`
injectively, agreeing on `A₀`, and maps on along any two maps that agree on `A₀`. -/
theorem exists_base {A Q : Type u} [Group A] [Group Q] {A₀ : Subgroup A} {i : ↥A₀ →* Q}
    (hi : Function.Injective i) :
    ∃ (P : Type u) (_ : Group P) (iQ : Q →* P) (iA : A →* P),
      Function.Injective iQ ∧ Function.Injective iA ∧ (∀ x, iQ (i x) = iA x) ∧
      ∀ {W : Type u} [Group W] (f : Q →* W) (g : A →* W), (∀ x, f (i x) = g x) →
        ∃ π : P →* W, π.comp iQ = f := by
  let F : Bool → GrpCat.{u} := fun b => bif b then GrpCat.of Q else GrpCat.of A
  let φ : ∀ b, ↥A₀ →* F b := fun b => match b with
    | true => i
    | false => A₀.subtype
  have hφ : ∀ b, Function.Injective (φ b) := fun b => by
    cases b
    exacts [A₀.subtype_injective, hi]
  refine ⟨PushoutI φ, inferInstance, PushoutI.of (φ := φ) true, PushoutI.of (φ := φ) false,
    PushoutI.of_injective hφ true, PushoutI.of_injective hφ false, fun x =>
      (PushoutI.of_apply_eq_base φ true x).trans (PushoutI.of_apply_eq_base φ false x).symm,
    fun {W} _ f g hfg => ?_⟩
  let h : ∀ b, F b →* W := fun b => match b with
    | true => f
    | false => g
  have hh : ∀ b, (h b).comp (φ b) = g.comp A₀.subtype := fun b => by
    cases b
    · rfl
    · exact MonoidHom.ext hfg
  exact ⟨PushoutI.lift h _ hh, MonoidHom.ext fun x =>
    PushoutI.lift_of (φ := φ) h _ hh (i := true) x⟩

variable {D Ip Im A : Type u} [Group D] [Group Ip] [Group Im] [Group A] {A₀ : Subgroup A}
  {C : Subgroup ↥A₀}

/-- **The first side injects, no proper power.**  Let the surface map to `C` by capping, the first
side to `C * ⟨t⟩` and the second to `A` with its strands in the locally indicable `A₀`, all with
sections, and let the gauge take all values invariant under the product of the strands, as it
does if that is no proper power.  Then both sides map to a group in which the slope at distance
`dist ≥ 2` dies, agreeing on the surface, injectively on the
first side if its kernel over `C * ⟨t⟩` is free and normally generated by the circles. -/
theorem exists_injective_primitive (hA : IsLocallyIndicable ↥A₀) (ip : D →* Ip) (im : D →* Im)
    (cap : D →* ↥C) (pp : Ip →* CoprodInt ↥C) (pm : Im →* A)
    (hpp : ∀ d, pp (ip d) = Coprod.inl (cap d)) (hpm : ∀ d, pm (im d) = ((cap d : ↥A₀) : A))
    {m : ℕ} (hm0 : 0 < m) (e : ℕ → D) (e_num : e (2 * m) = e 0) (a : ℕ → Ip) (b : ℕ → Im)
    (conj_plus : ∀ j < m, a j * ip (e (2 * j)) * (a j)⁻¹ = ip (e (2 * j + 1)))
    (conj_minus : ∀ j < m, b j * im (e (2 * j + 1)) * (b j)⁻¹ = im (e (2 * j + 2)))
    (he : ∀ l ≤ 2 * m, cap (e l) = 1)
    (hcap : ∀ d, cap d = 1 → d ∈ Subgroup.normalClosure {d' | ∃ l ≤ 2 * m, d' = e l})
    (α : ℕ → ↥A₀) (hb : ∀ j, pm (b j) = α j)
    (hη : ∀ j < m, pp (a j) ∉ (Coprod.inl : ↥C →* CoprodInt ↥C).range)
    (hα : ∀ j < m, α j ∉ C)
    (hp : HasSections pp fun j : Fin m => ip (e (2 * j)))
    (hm : HasSections pm fun j : Fin m => im (e (2 * j + 1)))
    {dist : ℕ} (hdist : 2 ≤ dist) (k : ℤ)
    (hgauge : ∀ (n : ℕ), 0 < n → ∀ (V : Type u) [AddCommGroup V] [Module ℚ V]
      (σ : CoprodInt ↥A₀ ⧸ strandRelations (fun q => pp (a q)) α m n → V),
      let π := QuotientGroup.mk' (strandRelations (fun q => pp (a q)) α m n)
      let a' := fun q => π (strandIncl C (pp (a q)))
      let b' := fun q => π (Coprod.inl (α q))
      (∀ x, σ ((strandWord a' b' m)⁻¹ * x) = σ x) →
      ∃ d : CoprodInt ↥C → _ → V, IsCocycle (π.comp (strandIncl C)) d ∧
        (∀ c, d (Coprod.inl c) = 0) ∧ ∀ x, ∑ i ∈ range n,
          strandSum a' b' (fun q => d (pp (a q))) (fun _ _ => 0) m
            ((strandWord a' b' m ^ i)⁻¹ * x) = σ x) :
    ∃ (W : Type u) (_ : Group W) (ψp : Ip →* W) (ψm : Im →* W),
      (∀ d, ψp (ip d) = ψm (im d)) ∧
      strandWord (fun j => ψp (a j)) (fun j => ψm (b j)) m ^ dist * ψp (ip (e 0)) ^ k = 1 ∧
      (IsFreeGroup pp.ker →
        pp.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => ip (e (2 * j))) →
        Function.Injective ψp) := by
  set N := Subgroup.normalClosure ({strandWord (fun q => strandIncl C (pp (a q)))
    (fun q => (Coprod.inl (α q) : CoprodInt ↥A₀)) m ^ dist} : Set (CoprodInt ↥A₀))
  set π := QuotientGroup.mk' N
  have hl : Function.Injective (π.comp Coprod.inl) := injective_mk_inl hA hη hα hm0 hdist
  have hr : Function.Injective (π.comp (strandIncl C)) := injective_mk_map hA hη hα hm0 hdist
  obtain ⟨P, _, iQ, iA, hiQ, hiA, hQA, -⟩ := exists_base hl
  have hbP : ∀ j, iA (pm (b j)) = iQ (π (Coprod.inl (α j))) := fun j => by
    rw [hb]; exact (hQA _).symm
  have hword : strandWord (fun j => iQ (π (strandIncl C (pp (a j))))) (fun j => iA (pm (b j))) m =
      iQ (strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) m) := by
    rw [map_strandWord iQ]
    exact strandWord_congr (fun _ _ => rfl) fun j _ => hbP j
  have hwn : strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) m ^
    dist =
      1 := by
    rw [← map_strandWord π, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  replace hgauge := hgauge dist (by omega)
  let F : Frame D Ip Im P :=
    { ip := ip
      im := im
      pp := (iQ.comp (π.comp (strandIncl C))).comp pp
      pm := iA.comp pm
      comm := fun d => by
        simp only [MonoidHom.comp_apply, hpp, hpm, Coprod.map_apply_inl]
        exact hQA _
      num := m
      num_pos := hm0
      e := e
      e_num := e_num
      a := a
      b := b
      conj_plus := conj_plus
      conj_minus := conj_minus
      dist := dist
      dist_pos := by omega
      word_pow := by
        show strandWord (fun j => iQ (π (strandIncl C (pp (a j))))) (fun j => iA (pm (b j))) m ^
          dist = 1
        rw [hword, ← map_pow, hwn, map_one]
      map_e := fun l hl => by simp [hpp, he l hl]
      absorb := fun V _ ε hε h0 =>
        let ⟨dm, hdm, hd⟩ := exists_absorb_of_mem_normalClosure (p := _) im (iA.comp pm)
          (MonoidHom.ext fun d => by
            simp only [MonoidHom.comp_apply, hpp, hpm, Coprod.map_apply_inl]
            exact (hQA _).symm)
          (s := {d | ∃ l ≤ 2 * m, d = e l}) (fun _ ⟨l, hl, h⟩ => by simp [h, hpp, he l hl])
          (fun d hd => hcap d (by
            refine Coprod.inl_injective ((hiQ.comp hr) ?_)
            simpa [hpp] using hd))
          hε fun _ ⟨l, hl, h⟩ => h ▸ h0 l hl
        ⟨_, dm, IsCocycle.zero _, hdm, fun _ _ _ => rfl, fun d x => by rw [zero_add, hd]⟩ }
  have hFw : F.word =
      iQ (strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) m) :=
        hword
  have hFprod : ∀ j, F.prod j =
      iQ (strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) j) :=
    fun j => (strandWord_congr (fun _ _ => rfl) fun i _ => hbP i).trans
      (map_strandWord iQ _ _ _).symm
  have hgF : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (σ : P → V),
      (∀ x, σ (F.word⁻¹ * x) = σ x) → ∃ δ : Ip → P → V, IsCocycle F.pp δ ∧
        (∀ d x, δ (F.ip d) x = 0) ∧ ∀ x, F.orbitSum
          (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
            (fun _ _ => 0) F.num) x = σ x := fun V _ _ σ hσ => by
    obtain ⟨δ, hδ, hδ0, hsum⟩ := exists_gauge_of_injective hiQ ((π.comp (strandIncl C)).comp pp)
      (Set.range ip) a (fun q => π (Coprod.inl (α q))) m dist
      (fun τ hτ => by
        obtain ⟨d, hd, hd0, hd'⟩ := hgauge V τ hτ
        exact ⟨fun i => d (pp i), hd.comp pp, Set.forall_mem_range.2 fun d' x => by
          show d (pp (ip d')) x = 0
          rw [hpp, hd0]; rfl, hd'⟩)
      σ (by rw [← hFw]; exact hσ)
    refine ⟨δ, hδ, fun d x => hδ0 _ ⟨d, rfl⟩ x, fun x => ?_⟩
    rw [← hsum x]
    show ∑ i ∈ range dist, _ = _
    rw [show (fun j => F.pm (F.b j)) = fun j => iQ (π (Coprod.inl (α j))) from funext hbP, hFw]
    rfl
  obtain ⟨W, hW, ψp, ψm, hag, hrel, hinj, -⟩ := F.exists_injective hgF k
    (hp.comp_injective (hiQ.comp hr)) (hm.comp_injective hiA)
  refine ⟨W, hW, ψp, ψm, hag, hrel, fun hfree hker => ?_⟩
  have hk : F.pp.ker = pp.ker := MonoidHom.ker_comp_of_injective _ _ (hiQ.comp hr)
  refine hinj (hk ▸ hfree) (hk ▸ hker) fun j hj j' hj' i h heq => ?_
  rw [hFprod, hFprod, hFw, ← map_zpow, ← map_inv, ← map_mul, ← map_mul] at heq
  obtain ⟨hjj, h1⟩ := eq_and_eq_one_of_strand_eq hA hη hα hm0 hdist hj hj' i (pp h) (hiQ heq)
  exact ⟨hjj, by show iQ (π (strandIncl C (pp h))) = 1; rw [h1, map_one]⟩

end Manifold3.CyclicSurgery.Tower
