import Canon.Algebra.Central.DivisionRing.Trace
import Canon.Skein.Structure.Proofs.Rank

/-!
# The rank of a ring over its centre: the two definitions agree

For a ring whose centre `Z` is a domain, `Ring.rankOverCenter` is the dimension of the ring over the
field of fractions of `Z`, after extension of scalars. It is the cardinal `Canon.rankOverCenter`,
which is defined for every ring: `SharedLemmasB.RankOverCenter.rankOverCenter_eq`. In particular the
rank of a skein algebra at a root of unity over its centre is the same in both senses.
-/

namespace SharedLemmasB.RankOverCenter

/-- Over a centre that is a domain the two ranks are the same cardinal, finite or infinite. -/
theorem rankOverCenter_eq (A : Type*) [Ring A] [IsDomain (Subring.center A)] :
    Ring.rankOverCenter A = Canon.rankOverCenter A :=
  rfl

end SharedLemmasB.RankOverCenter
